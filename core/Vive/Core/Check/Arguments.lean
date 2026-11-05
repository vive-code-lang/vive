import Vive.Source.Call
import Vive.Core.ValueInputs
import Vive.Core.Aliases
import Vive.Core.Check.Operands
import Vive.Core.SourceScope

/-! Check call arguments and projected byte windows, then resolve the target procedure. -/
namespace Vive.Core

open Check

/-- Pair each actual slot with its formal type after substitution. -/
def callArguments (indices : List Nat) (formals : List Slot) (bindings : List (String × Ty)) :=
  List.zipWith (fun i (formal : Slot) => (i, formal.ty.subst bindings)) indices formals

def checkCallArgs (d : Proc) (indices : List Nat) (args : List (Nat × Ty)) : Result Unit :=
  args.forM fun (i, formal) => checkCallArg d indices i formal

/-- Every argument in a checked call satisfied the actual slot check. -/
theorem checkCallArgs_member {d : Proc} {indices : List Nat} {args : List (Nat × Ty)}
    (ok : checkCallArgs d indices args = .ok ()) :
    ∀ a ∈ args, checkCallArg d indices a.1 a.2 = .ok () := by
  induction args with
  | nil => simp
  | cons a rest ih =>
    change (checkCallArg d indices a.1 a.2 >>= fun _ => checkCallArgs d indices rest) = .ok () at ok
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
  exact ⟨eq_of_beq matchesTy, Nat.le_antisymm atMost (List.count_pos_iff.mpr present)⟩

private def WindowActual.spelling (d : Proc) (a : WindowActual) : String :=
  let name := d.slots[a.slot]!.name
  let word : Arg → String := fun | .lit v => toString v | .reg i => d.slots[i]!.name
  match a.window with
  | none => name
  | some w => s!"{name}[{word w.start},{word w.count}]"

private def duplicateMessage (d : Proc) : List WindowActual → String
  | [] => "duplicate slot in call"
  | a :: rest => match rest.find? (fun b => !a.compatible b) with
    | some b => if a.formal.isByteView && b.formal.isByteView then
        s!"duplicate slot in call: cannot prove {a.spelling d} and {b.spelling d} disjoint"
      else "duplicate slot in call"
    | none => duplicateMessage d rest

def checkWindowArgs (d : Proc) (args : List WindowActual) : Result Unit := do
  unless args.Pairwise (fun a b => a.compatible b = true) do throw (duplicateMessage d args)
  args.forM fun a => checkCallType d a.slot a.formal

/-- A position that enters or leaves the call belongs to this exact descriptor. -/
def Proc.positionUses (d : Proc) (root : String) : Bool :=
  d.args.any fun s =>
    !s.ty.isByteView && (s.loanFrom == some root || s.secondView == some root || s.otherOrigins.contains root) &&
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
  by_cases h : args.Pairwise (fun a b => a.compatible b = true)
  · exact h
  · simp [checkWindowArgs, h, bind, Except.bind] at ok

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
  unless (slotAt d i).ty.isByteView do throw s!"'{base}' is not a byte view"
  return (i, some { position, start := ← wordArg d start, count := ← wordArg d count })

/-- Collect parameter evidence from matching constructors in the checked slot types. -/
partial def Check.inferCallBinding (name : String) (bindings : List (String × Ty)) (formal actual : Ty) :
    Result (List (String × Ty)) := do
  match formal, actual with
  | .var param, ty =>
    let some previous := bindings.lookup param | return (param, ty) :: bindings
    unless previous == ty do
      throw s!"spell the type arguments for '{name}' ('{param}' matches both '{previous.spelling}' and '{ty.spelling}')"
    return bindings
  | .named f fs, .named a ts =>
    if f != a || fs.length != ts.length then return bindings
    (fs.zip ts).foldlM (fun bs (x,y) => inferCallBinding name bs x y) bindings
  | .buf f, .buf a | .slots f, .slots a | .compact f, .compact a
  | .ref f, .ref a | .slice f, .slice a => inferCallBinding name bindings f a
  | _, _ => return bindings

def Check.inferredCallTypes (name : String) (params : List String) (bindings : List (String × Ty)) : Result (List Ty) :=
  params.mapM fun param => match bindings.lookup param with
    | some ty => pure ty
    | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"

def Check.resolveCall (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d : Proc) (spec : String) (names : List String)
    (resolved : Option (List Ty)) : Result Op := do
  let (name, spellings) ← nameArg spec
  let callee ← scope.resolve d.origin name
  -- Keep nominal identities chosen inside aliases; a caller may bind the very
  -- same spelling as a type parameter. Hand-built lines have only raw syntax.
  let types ← match resolved with
    | some ts => pure ts
    | none => spellings.mapM (parseTy d.params)
  let readActuals := fun () => do
    let actuals ← (Vive.Source.Call.parse names).bind name (ValueInputs.bindings d) callee.args.length
    actuals.zipIdx.mapM fun (token, i) => callActual d token i
  let inferredActuals ← if !callee.params.isEmpty && types.isEmpty && spellings.isEmpty then
    some <$> readActuals () else pure none
  let types ← match inferredActuals with
    | none => pure types
    | some actuals => do
      let bindings ← (callee.args.zip actuals).foldlM (fun bs (formal, actual) =>
        inferCallBinding name bs formal.ty (slotAt d actual.1).ty) []
      inferredCallTypes name callee.params bindings
  unless callee.params.length == types.length do throw s!"'{name}' expects {callee.params.length} type arguments"
  let bindings := callee.params.zip types
  types.forM (validTy p d.params false)
  Requirements.checkArguments p.records callee bindings
  let actuals ← match inferredActuals with
    | some actuals => pure actuals
    | none => readActuals ()
  for ((i,window), formal) in actuals.zip callee.args do
    if !formal.live && formal.ty.isByteView then
      unless (slotAt d i).ty == formal.ty && window.isNone do throw "a byte view result needs its exact descriptor type"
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
