import Vive.Core.TypeBindings
import Vive.Source.Call
import Vive.Core.ValueInputs
import Vive.Core.Aliases
import Vive.Core.Check.Operands
import Vive.Core.Check.WindowSeparation
import Vive.Core.SourceScope

/-! Check call arguments and projected byte windows, then resolve the target procedure. -/
namespace Vive.Core

open Check

/-- Pair each actual slot with its formal type after substitution. -/
def callArguments (indices : List Nat) (formals : List Slot) (bindings : List (String × Ty)) :=
  List.zipWith (fun i (formal : Slot) => (i, formal.ty.subst bindings)) indices formals

private def multiplicities (indices : List Nat) : Std.HashMap Nat Nat :=
  indices.foldr (fun i table => table.insert i (table.getD i 0 + 1)) {}

private theorem multiplicities_count (indices : List Nat) (i : Nat) :
    (multiplicities indices).getD i 0 = indices.count i := by
  induction indices with
  | nil => simp [multiplicities]
  | cons a rest ih =>
    change ((multiplicities rest).insert a ((multiplicities rest).getD a 0 + 1)).getD i 0 = _
    by_cases same : a = i
    · subst a; simp [Std.HashMap.getD_insert, ih]
    · simp [Std.HashMap.getD_insert, same, ih]

def checkCallArgs (d : Proc) (indices : List Nat) (args : List (Nat × Ty)) : Result Unit :=
  let counts := multiplicities indices
  args.forM fun (i,formal) =>
    if formal.requiresUniqueActual && counts.getD i 0 > 1 then .error "duplicate slot in call"
    else checkCallType d i formal

/-- Every argument in a checked call satisfied the actual slot check. -/
theorem checkCallArgs_member {d : Proc} {indices : List Nat} {args : List (Nat × Ty)}
    (ok : checkCallArgs d indices args = .ok ()) :
    ∀ a ∈ args, checkCallArg d indices a.1 a.2 = .ok () := by
  simp only [checkCallArgs,multiplicities_count] at ok
  change (args.forM fun (i,t) => checkCallArg d indices i t) = .ok () at ok
  induction args with
  | nil => simp
  | cons a rest ih =>
    change (checkCallArg d indices a.1 a.2 >>= fun _ => rest.forM fun (i,t) => checkCallArg d indices i t) = .ok () at ok
    cases h : checkCallArg d indices a.1 a.2 with
    | error e => rw [h] at ok; cases ok
    | ok u =>
      cases u
      rw [h] at ok
      exact List.forall_mem_cons.mpr ⟨h, ih ok⟩

/-- An admitted nominal argument has the declared name and all its type arguments,
    and the argument list uses its slot exactly once. Its field layout is irrelevant. -/
theorem checkCallArgs_named {d : Proc} {indices : List Nat} {args : List (Nat × Ty)}
    {i : Nat} {name : String} {params : List Ty} (slots : args.map Prod.fst = indices)
    (ok : checkCallArgs d indices args = .ok ()) (member : (i, .named name params) ∈ args) :
    d.slots[i]!.ty = .named name params ∧ indices.count i = 1 := by
  obtain ⟨unique, matchesTy⟩ := checkCallArg_admitted (checkCallArgs_member ok _ member)
  have atMost : indices.count i ≤ 1 := by simpa [Ty.requiresUniqueActual] using unique
  have present : i ∈ indices := slots ▸ List.mem_map.mpr ⟨_, member, rfl⟩
  rcases (Ty.acceptsCallArg_iff _ _).mp matchesTy with eq | shared
  · exact ⟨eq, Nat.le_antisymm atMost (List.count_pos_iff.mpr present)⟩
  rcases Ty.sharedView_cases shared with ⟨_,bad⟩ | ⟨_,_,bad⟩ <;> cases bad

private def WindowActual.spelling (d : Proc) (a : WindowActual) : String :=
  let name := d.slots[a.slot]!.name
  let word : Arg → String := fun | .lit v => toString v | .reg i => d.slots[i]!.name
  match a.window with
  | none => name
  | some w => s!"{name}[{word w.start},{word w.count}]"

private def duplicateMessage (d : Proc) (args : List WindowActual) : String :=
  match WindowSeparation.firstConflict args with
  | some (earlier,later) =>
    if earlier.formal.isByteView && later.formal.isByteView then
      s!"duplicate slot in call: cannot prove {earlier.spelling d} and {later.spelling d} disjoint"
    else "duplicate slot in call"
  | none => "duplicate slot in call"

def checkWindowArgs (d : Proc) (args : List WindowActual) : Result Unit := do
  if (WindowSeparation.conflict args).isSome then throw (duplicateMessage d args)
  args.forM fun a => checkCallType d a.slot a.formal

/-- A position that enters or leaves the call belongs to this exact descriptor. -/
def Proc.positionUses (d : Proc) (root : String) : Bool :=
  d.args.any fun s =>
    !s.ty.isByteView && s.roots.contains root &&
      (s.live || d.liveOnExit true s || d.liveOnExit false s)

def checkPositionWindows (d : Proc) (ws : List CallWindow) : Result Unit :=
  if ws.any (fun w => d.args[w.position]?.any (fun root => d.positionUses root.name)) then
    throw "a scoped position requires its original byte view across the call"
  else pure ()

theorem checked_position_unprojected {d : Proc} {ws : List CallWindow} {j : Nat} {root : Slot}
    (ok : checkPositionWindows d ws = .ok ()) (atRoot : d.args[j]? = some root)
    (held : d.positionUses root.name = true) : ∀ w ∈ ws, w.position ≠ j := by
  intro w hw equal
  have conflict : ws.any (fun v => d.args[v.position]?.any (fun s => d.positionUses s.name)) = true :=
    List.any_eq_true.mpr ⟨w, hw, by simp [equal, atRoot, held]⟩
  simp [checkPositionWindows, conflict] at ok

theorem checkWindowArgs_pairs {d : Proc} {args : List WindowActual}
    (ok : checkWindowArgs d args = .ok ()) : args.Pairwise (fun a b => a.compatible b = true) := by
  cases h : WindowSeparation.conflict args with
  | none => exact WindowSeparation.separated h
  | some clash => simp [checkWindowArgs,h,bind,Except.bind] at ok

/-- An owning or reference actual stays unique even in a windowed call. -/
theorem checkWindowArgs_distinct {d : Proc} {args : List WindowActual} {a b : WindowActual}
    (ok : checkWindowArgs d args = .ok ()) (pair : List.Sublist [a,b] args)
    (other : a.formal.isByteView = false ∨ b.formal.isByteView = false)
    (nonScalar : a.formal.isScalar = false ∨ b.formal.isScalar = false) : a.slot ≠ b.slot := by
  intro same
  have allowed := List.pairwise_iff_forall_sublist.mp (checkWindowArgs_pairs ok) pair
  rcases other with h | h <;> rcases nonScalar with n | n <;>
    simp [WindowActual.compatible, same, h, n] at allowed

/-- A projected actual still occupies its original slot for call compatibility;
    its scalar bounds are read before any actual is transferred. -/
def Check.callActual (d : Proc) (token : String) (position : Nat) : Result (Nat × Option CallWindow) := do
  if !token.contains '[' then return (← slotIndex d token, none)
  let malformed : Result (Nat × Option CallWindow) := throw s!"expected view[offset,count], got '{token}'"
  let [base, range] := token.splitOn "[" | malformed
  if !range.endsWith "]" then return ← malformed
  let [start, count] := (range.dropRight 1).splitOn "," | malformed
  let i ← slotIndex d base
  let ty := (slotAt d i).ty
  unless ty.isByteView || ty.lendsOctets .bytes do throw s!"'{base}' is not a byte view"
  return (i, some { position, start := ← wordArg d start, count := ← wordArg d count })

def Check.inferredCallTypes (name : String) (params : List String) (bindings : List (String × Ty)) : Result (List Ty) :=
  params.mapM fun param => match bindings.lookup param with
    | some ty => pure ty
    | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"

/-- Infer omitted type arguments once from the known actuals. A vacant discarded
    result contributes no type evidence. -/
def Check.callTypes (callee : Proc) (d : Proc) (spelled : List Ty)
    (actuals : List (Option (Nat × Option CallWindow))) (methods : MethodTable := []) : Result (List Ty) := do
  if callee.params.isEmpty || !spelled.isEmpty then return spelled
  let bindings ← (callee.args.zip actuals).foldlM (init := []) fun bs (formal, actual) =>
    match actual with
    | some (i,_) => inferCallBinding callee.name bs formal.ty (slotAt d i).ty
    | none => pure bs
  if callee.interfaceMember.isSome then
    if let some receiver := bindings.lookup "Self" then
      if let some choices := methods.lookup callee.name then
        if let some (types,_) := choices.targets.find? (fun t => t.1.head? == some receiver) then
          -- resolveCall checks every actual against this unique associated tuple.
          return types
        if let .named n args := receiver then
          if let some family := choices.families.lookup n then
            return receiver :: family.types args
  inferredCallTypes callee.name callee.params bindings

def Check.resolveCall (p : Program) (methods : MethodTable) (d callee : Proc) (types : List Ty)
    (actuals : List (Nat × Option CallWindow)) : Result Op := do
  let name := callee.name
  unless callee.params.length == types.length do throw s!"'{name}' expects {callee.params.length} type arguments"
  let bindings := callee.params.zip types
  types.forM (validTy p d.params false)
  Requirements.checkArguments p.records callee bindings
  for ((i,window), formal) in actuals.zip callee.args do
    if !formal.live && (slotAt d i).ty.isWindow then
      unless (slotAt d i).ty == formal.ty.subst bindings && window.isNone do
        throw "a view result needs its exact descriptor type"
    let actual := (slotAt d i).brand
    let owned := fun (b : Option Vive.Core.IR.FieldIdentity) => b.all (·.owner == d.origin)
    unless actual == formal.brand || (d.origin == callee.origin && owned actual && owned formal.brand) do
      throw s!"frame mismatch calling '{name}' at '{formal.name}'"
  let indices := actuals.map Prod.fst
  let windows := actuals.filterMap Prod.snd
  if windows.isEmpty then
    checkCallArgs d indices (callArguments indices callee.args bindings)
  else
    checkWindowArgs d (actuals.zipWith (fun (i, w) (f : Slot) =>
      ⟨i, f.ty.subst bindings, w⟩) callee.args)
    checkPositionWindows callee windows
  if callee.floatFamily then
    let [Ty.fp precision] := types | throw s!"'{name}' requires one concrete f32 or f64 argument"
    return .call (callee.floatInstanceName precision) [] indices windows
  -- Binding tuples are concrete. A known implementation gives flow and fault
  -- checking its exact effects; open calls are resolved at reachable instances.
  if callee.isMethod || !callee.params.isEmpty then
    if let some target := methods.target? callee.name types then
      return .call target [] indices windows
  return .call callee.name types indices windows

end Vive.Core
