import Vive.Values.Aliases
import Vive.Values.Check.CallAccess
import Vive.Values.LiteralTable
import Vive.Values.ScopedRecords
import Vive.Values.SourceScope

/-! Resolve typed operands, generic call arguments, and projected byte windows. -/
namespace Vive.Values

def Check.findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

def Check.findRecord (p : Program) (name : String) : Result Record :=
  (findDecl? p.records Record.name name).elim (.error s!"unknown record '{name}'") .ok

open Check

partial def Check.validTy (p : Program) (params : List String) (scopedSlot : Bool) : Ty → Result Unit
  | .word | .fp _ | .owner => pure ()
  | .span => throw "a borrowed span cannot be stored or used as a type argument"
  | .bytes | .mutbytes => throw "a borrowed byte view cannot be stored or used as a type argument"
  | .ref _ => throw "a borrowed reference cannot be stored or used as a type argument"
  | .slice _ => throw "a borrowed slice cannot be stored or used as a type argument"
  | .var n => unless params.contains n do throw s!"unknown type parameter '{n}'"
  | .named n args => do
    let r ← findRecord p n
    unless args.length == r.params.length do throw s!"'{n}' expects {r.params.length} type arguments"
    if r.isScoped && !scopedSlot then
      throw s!"scoped record '{n}' cannot be stored or used as a type argument"
    args.forM (validTy p params false)
  | .buf e | .slots e | .compact e => validTy p params false e

/-- Structural keys observe contents. A record may instead choose fields for
    shared ordering alone, leaving the other fields outside the comparison. -/
private partial def eligible (p : Program) (bounded : List String) (ordering : Bool) : Ty → Bool
  | .word | .owner => true
  | .fp _ | .span | .bytes | .mutbytes | .buf _ | .slots _ | .compact _ | .ref _ | .slice _ => false
  | .var n => bounded.contains n
  | .named n args =>
    match p.records.find? (·.name == n) with
    | none => false
    | some r =>
      if r.hasOrderProjection then
        ordering && (r.orderFieldsAt args).all fun f => eligible p bounded true f.ty
      else !r.isResource && !r.isHostOwned && (r.fieldsAt args).all fun f => eligible p bounded ordering f.ty

def Check.requireKey (p : Program) (d : Proc) (t : Ty) : Result Unit := do
  unless eligible p d.keyParams false t do throw s!"'{t.spelling}' does not satisfy the key bound"

def Check.requireOrder (p : Program) (d : Proc) (t : Ty) : Result Unit := do
  unless eligible p (d.keyParams ++ d.orderParams) true t do throw s!"'{t.spelling}' does not satisfy the order bound"

private def withNamedSlot (d : Proc) (name : String) (found : Nat → Slot → Result α) : Result α :=
  search d.args 0 fun i => search d.locals i fun _ => throw s!"unknown slot '{name}'"
where
  search (slots : List Slot) (i : Nat) (missing : Nat → Result α) : Result α :=
    match slots with
    | [] => missing i
    | slot :: rest => if slot.name == name then found i slot else search rest (i + 1) missing

def Check.slotIndex (d : Proc) (name : String) : Result Nat :=
  withNamedSlot d name fun i _ => pure i

def Check.slotAt (d : Proc) (i : Nat) : Slot := search d.args i
where
  search : List Slot → Nat → Slot
    | [], i => d.locals[i]!
    | slot :: _, 0 => slot
    | _ :: rest, i + 1 => search rest i

private theorem slotAt_spec (d : Proc) (i : Nat) : Check.slotAt d i = d.slots[i]! := by
  have search_eq (xs : List Slot) (j : Nat) :
      Check.slotAt.search d xs j = (xs ++ d.locals)[j]! := by
    induction xs generalizing j with
    | nil => rfl
    | cons slot xs ih =>
      cases j with
      | zero => simp [Check.slotAt.search]
      | succ j => simpa [Check.slotAt.search] using ih j
  exact search_eq d.args i

private partial def scopedTy : Ty → String
  | .var n => "parameter " ++ n
  | .named n [] => "record " ++ n
  | .named n args => n ++ "<" ++ String.intercalate "," (args.map scopedTy) ++ ">"
  | .buf t => "buffer<" ++ scopedTy t ++ ">"
  | .slots t => "slots<" ++ scopedTy t ++ ">"
  | .slice t => "slice<" ++ scopedTy t ++ ">"
  | .ref t => "ref<" ++ scopedTy t ++ ">"
  | t => t.spelling

private def typeMismatch (slot : Slot) (ty : Ty) : String :=
  let showTy := if slot.ty.spelling == ty.spelling then scopedTy else Ty.spelling
  s!"'{slot.name}': expected {showTy ty}, found {showTy slot.ty}"

def Check.expectTy (slot : Slot) (ty : Ty) : Result Unit := do
  unless slot.ty == ty do throw (typeMismatch slot ty)

def Check.typedSlot (d : Proc) (name : String) (ty : Ty) : Result Nat :=
  withNamedSlot d name fun i slot => do
    expectTy slot ty
    return i

def Check.wordArg (d : Proc) (s : String) : Result Arg := do
  if let some value ← wordLiteral? s then return .lit value
  return .reg (← typedSlot d s .word)

def Check.floatSlot (d : Proc) (name : String) : Result (Nat × IEEE.Precision) :=
  withNamedSlot d name fun i slot => do
    let .fp prec := slot.ty | throw s!"'{name}' must have type f32 or f64"
    return (i,prec)

def Check.loanTarget (d : Proc) (n : String) (ty : Ty) : Result Nat := do
  let dst ← typedSlot d n ty
  if dst < d.args.length && (slotAt d dst).loanFrom.isNone then throw "a borrowed parameter cannot be rebound"
  return dst

def Check.localRef (d : Proc) (n : String) (elem : Ty) := loanTarget d n (.ref elem)

def Check.malformedInstruction (words : List String) : Result Op :=
  throw s!"unknown or malformed instruction '{String.intercalate " " words}'"

private def checkCallType (d : Proc) (i : Nat) (formal : Ty) : Result Unit :=
  let slot := slotAt d i
  if formal.acceptsCallArg slot.ty then .ok () else .error (typeMismatch slot formal)

def checkCallArg (d : Proc) (indices : List Nat) (i : Nat) (formal : Ty) : Result Unit :=
  if formal.requiresUniqueActual && indices.count i > 1 then .error "duplicate slot in call"
  else checkCallType d i formal

/-- The concrete invocation checker grants only the formal's permission, and
    an owning or exclusive whole-view formal cannot share a repeated actual. -/
theorem checkCallArg_admitted {d : Proc} {indices : List Nat} {i : Nat} {formal : Ty}
    (ok : checkCallArg d indices i formal = .ok ()) :
    (formal.requiresUniqueActual && indices.count i > 1) = false ∧
    formal.acceptsCallArg d.slots[i]!.ty = true := by
  simp only [checkCallArg, checkCallType, slotAt_spec] at ok
  split at ok
  · cases ok
  · split at ok
    · simp_all [slotAt_spec]
    · cases ok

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
    (s.loanFrom == some root || s.secondView == some root || s.otherOrigins.contains root) &&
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
private def callActual (d : Proc) (token : String) (position : Nat) : Result (Nat × Option CallWindow) := do
  if !token.contains '[' then return (← slotIndex d token, none)
  let malformed : Result (Nat × Option CallWindow) := throw s!"expected view[offset,count], got '{token}'"
  let [base, range] := token.splitOn "[" | malformed
  if !range.endsWith "]" then return ← malformed
  let [start, count] := (range.dropRight 1).splitOn "," | malformed
  let i ← slotIndex d base
  unless (slotAt d i).ty.isByteView do throw s!"'{base}' is not a byte view"
  return (i, some { position, start := ← wordArg d start, count := ← wordArg d count })

/-- Collect parameter evidence from matching constructors in the checked slot types. -/
private partial def inferCallBinding (name : String) (bindings : List (String × Ty)) (formal actual : Ty) :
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
    unless names.length == callee.args.length do throw s!"'{name}' expects {callee.args.length} arguments"
    names.zipIdx.mapM fun (token, i) => callActual d token i
  let inferredActuals ← if !callee.params.isEmpty && types.isEmpty && spellings.isEmpty then
    some <$> readActuals () else pure none
  let types ← match inferredActuals with
    | none => pure types
    | some actuals => do
      let bindings ← (callee.args.zip actuals).foldlM (fun bs (formal, actual) =>
        inferCallBinding name bs formal.ty (slotAt d actual.1).ty) []
      callee.params.mapM fun param => match bindings.lookup param with
        | some ty => pure ty
        | none => throw s!"spell the type arguments for '{name}' (no slot determines '{param}')"
  unless callee.params.length == types.length do throw s!"'{name}' expects {callee.params.length} type arguments"
  let bindings := callee.params.zip types
  for (param, t) in bindings do
    validTy p d.params false t
    if callee.keyParams.contains param then requireKey p d t
    if callee.orderParams.contains param then requireOrder p d t
  let actuals ← match inferredActuals with
    | some actuals => pure actuals
    | none => readActuals ()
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

end Vive.Values
