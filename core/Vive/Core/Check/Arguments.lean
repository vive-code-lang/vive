import Vive.Core.TypeBindings
import Vive.Source.Call
import Vive.Core.ValueInputs
import Vive.Core.Aliases
import Vive.Core.Check.Operands
import Vive.Core.Check.SlotType
import Vive.Core.Check.WindowSeparation
import Vive.Core.SourceScope

/-! Check call arguments and projected windows, then resolve the target procedure. -/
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

def checkCallArgs (d : Proc) (indices : List Nat) (args : List (Nat × Ty))
    (read : Ordinals d := .direct d) : Result Unit :=
  let counts := multiplicities indices
  args.forM fun (i,formal) =>
    if formal.requiresUniqueActual && counts.getD i 0 > 1 then .error "duplicate slot in call"
    else checkCallType d i formal read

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
  rcases Ty.sharedView_cases shared with ⟨_ | _,_,bad⟩ | ⟨_,_,bad⟩ <;> cases bad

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

def checkWindowArgs (d : Proc) (args : List WindowActual) (read : Ordinals d := .direct d) : Result Unit := do
  if (WindowSeparation.conflict args).isSome then throw (duplicateMessage d args)
  args.forM fun a => checkCallType d a.slot a.formal read

/-- A returned window carries its own extent and retains the caller's backing.
    A position in that backing requires the original descriptor. -/
def Proc.positionUses (d : Proc) (root : String) : Bool :=
  d.args.any fun s =>
    !s.ty.isWindow && s.roots.contains root &&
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
def Check.OperandScope.callActual (d : OperandScope) (token : String) (position : Nat) : Result (Nat × Option CallWindow) := do
  if !token.contains '[' then return (← d.index token, none)
  let malformed : Result (Nat × Option CallWindow) := throw s!"expected view[offset,count], got '{token}'"
  let [base, range] := token.splitOn "[" | malformed
  if !range.endsWith "]" then return ← malformed
  let [start, count] := (range.dropRight 1).splitOn "," | malformed
  let i ← d.index base
  let ty := (d.slot i).ty
  unless ty.isWindow || ty.sliceElement?.isSome do
    throw s!"'{base}' cannot supply a window"
  return (i, some { position, start := ← d.word start, count := ← d.word count })

def Check.inferredCallTypes (name : String) (params : List String) (bindings : List (String × Ty)) : Result (List Ty) :=
  params.mapM fun param => match bindings.lookup param with
    | some ty => pure ty
    | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"

/-- Infer omitted type arguments once from the known actuals. A vacant discarded
    result contributes no type evidence. -/
def Check.callTypes (callee : Proc) (d : Proc) (spelled : List Ty)
    (actuals : List (Option (Nat × Option CallWindow))) (methods : MethodTable := [])
    (read : Ordinals d := .direct d) : Result (List Ty) := do
  if callee.params.isEmpty || !spelled.isEmpty then return spelled
  let bindings ← (callee.args.zip actuals).foldlM (init := []) fun bs (formal, actual) =>
    match actual with
    | some (i,_) => inferCallBinding callee.sourceName bs formal.ty (read.val i).ty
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
  inferredCallTypes callee.sourceName callee.params bindings

/-- Find the concrete declaration selected by a fixed binding or a
    float-family application. Other calls keep their lexical header. -/
def Check.specialization (methods : MethodTable) (d : Proc) (types : List Ty) : Result (Option String) := do
  if d.floatFamily then
    let [Ty.fp precision] := types | throw s!"'{d.name}' requires one concrete f32 or f64 argument"
    return some (d.floatInstanceName precision)
  if d.isMethod || !d.params.isEmpty then return methods.target? d.name types
  return none

def Check.callTarget (p : Program) (methods : MethodTable) (d : Proc) (types : List Ty) : Result (Proc × List Ty) := do
  let some name ← specialization methods d types | return (d,types)
  let target ← findProc p name
  unless target.params.isEmpty do throw s!"'{name}' expects {target.params.length} type arguments"
  return (target,[])

def Check.checkFrameArg (d requested target : Proc) (bindings : List (String × Ty)) (i : Nat) (window : Option CallWindow)
    (formal : Slot) (read : Ordinals d := .direct d) : Result Unit := do
  if window.isSome && !formal.ty.isByteView then throw "byte window requires a byte formal"
  let slot := read.val i
  if !formal.live && slot.ty.isWindow then
    unless slot.ty == formal.ty.subst bindings && window.isNone do
      throw "a view result needs its exact descriptor type"
  let actual := slot.brand
  let owned := fun (b : Option Vive.Core.IR.FieldIdentity) => b.all (·.owner == d.origin)
  unless actual == formal.brand || (d.origin == requested.origin && d.origin == target.origin &&
      owned actual && owned formal.brand) do
    throw s!"frame mismatch calling '{requested.name}' at '{formal.name}'"

/-- Visit the issued slots in declaration order. Both lists must end
    together for every argument to have a checked formal position. -/
def Check.checkFrameArgs (d requested target : Proc) (bindings : List (String × Ty))
    (actuals : List (Nat × Option CallWindow)) (formals : List Slot) (read : Ordinals d := .direct d) : Result Unit :=
  match actuals,formals with
  | [], [] => pure ()
  | (i,w) :: more, f :: fs => do
    checkFrameArg d requested target bindings i w f read
    checkFrameArgs d requested target bindings more fs read
  | _, _ => throw s!"'{target.name}' expects {target.args.length} arguments"

def Check.resolveCall (p : Program) (methods : MethodTable) (d requested : Proc) (types : List Ty)
    (actuals : List (Nat × Option CallWindow)) (read : Ordinals d := .direct d) : Result Op := do
  unless requested.params.length == types.length do throw s!"'{requested.name}' expects {requested.params.length} type arguments"
  types.forM (validTy p d.params false)
  Requirements.checkArguments p.records requested (requested.params.zip types)
  let (callee,types) ← callTarget p methods requested types
  let bindings := callee.params.zip types
  checkFrameArgs d requested callee bindings actuals callee.args read
  let indices := actuals.map Prod.fst
  let windows := actuals.filterMap Prod.snd
  if windows.isEmpty then
    checkCallArgs d indices (callArguments indices callee.args bindings) read
  else
    checkWindowArgs d (actuals.zipWith (fun (i, w) (f : Slot) =>
      ⟨i, f.ty.subst bindings, w⟩) callee.args) read
    checkPositionWindows callee windows
  return .call callee.name types indices windows

theorem Check.resolveCall_direct (read : Ordinals d) :
    resolveCall p m d f ts xs read = resolveCall p m d f ts xs := by rw [read.eq_direct]

theorem Check.callTypes_direct (read : Ordinals d) :
    callTypes f d ts xs m read = callTypes f d ts xs m := by rw [read.eq_direct]

end Vive.Core
