import Vive.Values.ByteMap
import Vive.Values.Aliases
import Vive.Values.LiteralTable
import Vive.Values.SourceScope
import Vive.Values.Foreign
import Vive.Values.ScopedRecords

/-! Resolve source declarations, call arguments, and instructions into typed Core operations. -/
namespace Vive.Values

def Check.atSource (loc : String) (r : Result α) : Result α :=
  r.mapError fun msg => s!"{loc}: {msg}"

open Check

private def unique [BEq α] (what : String) (xs : List α) : Result Unit := do
  unless xs.eraseDups.length == xs.length do throw s!"duplicate {what}"

def Check.findRecord (p : Program) (name : String) : Result Record :=
  (findDecl? p.records Record.name name).elim (.error s!"unknown record '{name}'") .ok

def Check.findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

private def checkParams (params : List String) : Result Unit := do
  unique "type parameter" params
  for name in params do
    if reservedTypeName name then throw s!"reserved type parameter '{name}'"

/-- Check every width even when no entry reaches the family. Calls keep their
    source spelling and the concrete type arguments chosen in their lexical scope. -/
def Check.floatImplementations (scope : ProcedureScope) (d : Proc) : Result (List Proc) := do
  let parameter ← problemAt d.location do
    checkParams d.params
    unless d.isPrivate && d.keyParams.isEmpty && d.orderParams.isEmpty &&
        d.foreignSymbol.isNone && d.byteMap.isNone && d.tabulate.isNone do
      throw "a float parameter requires an ordinary private, single-parameter procedure"
    let [parameter] := d.params | throw "a float parameter must be the only type parameter"
    for precision in floatFamilyDomain do
      if scope.names.contains (d.floatInstanceName precision) then throw "duplicate procedure name"
    pure parameter
  let body ← d.body.mapM fun line => do
    if line.resolvedCall.isSome then return line
    let "call" :: target :: _ := line.words | return line
    problemAt line.location do
      let (_, args) ← nameArg target
      return { line with resolvedCall := some (← args.mapM (parseTy d.params)) }
  return floatFamilyDomain.map fun precision =>
    let bindings := [(parameter, Ty.fp precision)]
    let slot := fun (s : Slot) => { s with ty := s.ty.subst bindings }
    let line := fun (l : Line) => match l.resolvedCall with
      | none => l
      | some ts => { l with resolvedCall := some (ts.map (·.subst bindings)) }
    { d with
      name := d.floatInstanceName precision
      params := []
      floatFamily := false
      args := d.args.map slot
      locals := d.locals.map slot
      body := body.map line }

private partial def validTy (p : Program) (params : List String) (scopedSlot : Bool) : Ty → Result Unit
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

private partial def recordDeps : Ty → List String
  | .word | .fp _ | .owner | .span | .bytes | .mutbytes | .var _ => []
  | .named n args => n :: args.flatMap recordDeps
  | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e

/-- Reject cycles even through storage: a dynamically sized field has a fixed
    descriptor, but its element specialization and destructor must also be finite.
    Repeated concrete applications such as Box<Box<word>> need no recursive declaration. -/
private def checkRecords (p : Program) : Result (List Record) := do
  unique "record name" (p.records.map (·.name))
  for r in p.records do
    if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
    checkParams r.params
    if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
      throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
    if let some root := r.anchor then
      unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
      match root with
      | .slice elem => validTy p r.params false elem
      | _ => validTy p r.params false root
    unique s!"field in '{r.name}'" (r.fields.map (·.name))
    if r.anchorField.isSome then
      let [inner] := r.fields | throw "a scoped projection requires one nested position"
      unless r.readableFields.isEmpty do throw "a nested position cannot be exposed as a borrowed field"
      let some (_, field) := r.rootProjection? p.records | throw "unknown or private scoped projection"
      unless inner.ty.scopeRoot? p.records == some field.ty do
        throw "nested position must be scoped to the declared field type"
    if r.pairedFields.isSome then
      unless r.isPrivate && !r.isResource && r.anchor.isNone && r.readableFields.isEmpty do
        throw "a paired position must be private with unexposed fields"
      unless (r.pairRoots? p.records (r.params.map Ty.var)).isSome do
        throw "a paired record requires two distinct fields with single scoped roots"
    for f in r.fields do
      let role := r.pairedFields.any (fun (a,b) => f.name == a || f.name == b)
      atSource (f.location.getD s!"{r.name}.{f.name}") (validTy p r.params (r.anchorField.isSome || role) f.ty)
  let mut sorted : List Record := []
  let mut pending := p.records
  for _ in [:p.records.length] do
    if pending.isEmpty then break
    let names := sorted.map (·.name)
    let (ready, rest) := pending.partition fun r =>
      r.fields.all fun f => (recordDeps f.ty).all names.contains
    if ready.isEmpty then throw s!"cyclic record layout: {String.intercalate ", " (pending.map (·.name))}"
    sorted := sorted ++ ready
    pending := rest
  return sorted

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

private def requireKey (p : Program) (d : Proc) (t : Ty) : Result Unit := do
  unless eligible p d.keyParams false t do throw s!"'{t.spelling}' does not satisfy the key bound"

private def requireOrder (p : Program) (d : Proc) (t : Ty) : Result Unit := do
  unless eligible p (d.keyParams ++ d.orderParams) true t do throw s!"'{t.spelling}' does not satisfy the order bound"

private def checkView (d : Proc) (s : Slot) (name : String) (root : Ty) : Result Unit := do
  let some parent := d.slots.find? (·.name == name) | throw s!"unknown scoped view '{name}'"
  let view := root.anchorView
  unless parent.ty == view do throw s!"scoped record '{s.name}' needs {view.spelling}"
  if d.args.any (·.name == s.name) then
    unless d.args.any (fun arg => arg.name == name && arg.live) && d.yes.contains name && d.no.contains name do
      throw s!"scoped argument '{s.name}' needs an incoming view on both exits"

/-- The declaration checker binds to the actual named slot with the required
    descriptor type. A position formal also requires that slot on both exits. -/
theorem Check.admitted_anchor_view {d : Proc} {s : Slot} {name : String} {root : Ty}
    (ok : checkView d s name root = .ok ()) :
    ∃ parent, d.slots.find? (·.name == name) = some parent ∧ parent.ty = root.anchorView ∧
      (d.args.any (·.name == s.name) = true →
       (d.args.any (fun arg => arg.name == name && arg.live) && d.yes.contains name && d.no.contains name) = true) := by
  cases found : d.slots.find? (·.name == name) with
  | none => simp [checkView, found, bind, Except.bind, pure, Except.pure, throw] at ok
  | some parent =>
    by_cases same : (parent.ty == root.anchorView) = true
    · refine ⟨parent, rfl, eq_of_beq same, ?_⟩
      intro formal
      simp [checkView, found, same, formal, bind, Except.bind, pure, Except.pure, throw] at ok
      obtain ⟨arg, member, named, live, yes, no⟩ := ok
      simp
      exact ⟨⟨⟨arg, member, named, live⟩, yes⟩, no⟩
    · simp [checkView, found, same, bind, Except.bind, pure, Except.pure, throw] at ok

private def checkDecl (p : Program) (d : Proc) : Result Unit := do
  checkParams d.params
  unique "type constraint" (d.keyParams ++ d.orderParams)
  for n in d.keyParams ++ d.orderParams do
    unless d.params.contains n do throw s!"unknown constrained type parameter '{n}'"
  unique "slot name" (d.slots.map (·.name))
  for s in d.slots do
    match s.ty.scopedRoots? p.records with
    | some (.pair left right) =>
      let some first := s.loanFrom | throw s!"paired position '{s.name}' must name both exact views"
      let some second := s.secondView | throw s!"paired position '{s.name}' must name both exact views"
      unless s.otherOrigins.isEmpty do throw "a paired position must name both exact views"
      checkView d s first left
      checkView d s second right
    | some (.single root) =>
      unless s.otherOrigins.isEmpty && s.secondView.isNone do throw "a scoped record requires one exact shared view"
      let some src := s.loanFrom | throw s!"scoped record '{s.name}' must name its shared view"
      checkView d s src root
    | none =>
      if s.secondView.isSome then throw "an ordered pair of exact views requires a paired position"
  for a in d.args do
    if (a.ty.scopedRoots? p.records).isSome then continue
    if let some src := a.loanFrom then
      unless !a.live && (a.ty matches .ref _ | .slice _) && (d.yes.contains a.name || d.no.contains a.name) do
        throw s!"borrow source on '{a.name}' requires a vacant borrowed result"
      for origin in src :: a.otherOrigins do
        let some parent := d.args.find? (·.name == origin) | throw s!"unknown borrow source '{origin}'"
        unless parent.live && (parent.ty matches .ref _ | .slice _) && d.yes.contains origin && d.no.contains origin do
          throw s!"borrow source '{origin}' must be an incoming reference or slice on both exits"
    else if a.ty.isBorrowed && !(a.live && d.yes.contains a.name && d.no.contains a.name) then
      throw s!"borrowed parameter '{a.name}' must remain live on both exits"
  for s in d.locals do
    if s.loanFrom.isSome && (s.ty.scopedRoots? p.records).isNone then
      throw "only borrowed results or scoped records can declare a borrow source"
    if s.ty.isByteView then throw s!"byte view '{s.name}' must be a borrowed parameter"
    if s.live then throw s!"local '{s.name}' must start vacant"
  for names in [d.yes, d.no] do
    unique "argument in return signature" names
    for name in names do
      unless d.args.any (·.name == name) do throw s!"unknown return argument '{name}'"
  unique "label" (d.labels.map Prod.fst)
  for (name, pc) in d.labels do
    unless pc < d.body.size do throw s!"label '{name}' has no instruction"
  if let some symbol := d.foreignSymbol then
    unless d.isPrivate && d.params.isEmpty && d.keyParams.isEmpty && d.orderParams.isEmpty &&
        d.args.all (fun s => s.ty == .word || s.ty == .buf .word) && d.locals.isEmpty && d.labels.isEmpty &&
        d.body.isEmpty && d.tabulate.isNone && d.byteMap.isNone do
      throw "foreign leaves must be private, non-generic declarations of words or owned word buffers without a body"
    unless d.args.all (Foreign.transfersOnSuccess d) do
      throw "a foreign word buffer must transfer on success and keep its entry occupancy on refusal"
    unless Foreign.isCSymbol symbol do
      throw "foreign symbol must be an ASCII C identifier, not a C keyword"
  else if d.body.isEmpty then throw "empty procedure"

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

private def expectTy (slot : Slot) (ty : Ty) : Result Unit := do
  unless slot.ty == ty do throw (typeMismatch slot ty)

private def typedSlot (d : Proc) (name : String) (ty : Ty) : Result Nat :=
  withNamedSlot d name fun i slot => do
    expectTy slot ty
    return i

private def wordArg (d : Proc) (s : String) : Result Arg := do
  if let some value ← wordLiteral? s then return .lit value
  return .reg (← typedSlot d s .word)

private def bufferElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .buf elem := slot.ty | throw s!"'{slot.name}' is not a buffer"
  return elem

private def compactElem (d : Proc) (i : Nat) : Result Ty := do
  let .compact t := (slotAt d i).ty | throw "expected a compaction cursor"
  return t

private def slotsElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .slots elem := slot.ty | throw s!"'{slot.name}' is not indexed storage"
  return elem

private def refElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .ref elem := slot.ty | throw s!"'{slot.name}' is not a reference"
  return elem

private def loanTarget (d : Proc) (n : String) (ty : Ty) : Result Nat := do
  let dst ← typedSlot d n ty
  if dst < d.args.length && (slotAt d dst).loanFrom.isNone then throw "a borrowed parameter cannot be rebound"
  return dst

private def localRef (d : Proc) (n : String) (elem : Ty) := loanTarget d n (.ref elem)

private def fieldsFor (p : Program) (d : Proc) (record : Nat) (names : List String) : Result (List Nat) := do
  let slot := slotAt d record
  let .named name args := slot.ty | throw s!"'{slot.name}' is not a record"
  let r ← findRecord p name
  if r.isHostOwned then throw s!"opaque host type '{name}' cannot be packed or unpacked"
  unless r.canOpenFrom (some d.origin) do throw s!"record '{name}' is private to its module"
  unless names.length == r.fields.length do throw s!"'{name}' has {r.fields.length} fields"
  let fields ← names.mapM (slotIndex d)
  unique "slot in record transfer" (record :: fields)
  for (i, f) in fields.zip (r.fieldsAt args) do expectTy (slotAt d i) f.ty
  return fields

/-- An exclusive byte view can be lent to a read-only formal for a call. -/
def Ty.reborrowsAs : Ty → Ty → Bool
  | .mutbytes, .bytes => true
  | _, _ => false

/-- Byte parameters admit either shared access or exclusive access according
    to the formal. All other formals require the exact type. -/
def Ty.acceptsCallArg (formal actual : Ty) : Bool := match formal with
  | .bytes => actual.isByteView
  | .mutbytes => (actual matches .mutbytes)
  | _ => actual == formal

/-- Repeated scalar positions also require a read-only body in ScalarInputs.checkCalls. -/
def Ty.requiresUniqueActual : Ty → Bool
  | .bytes | .word | .fp _ => false
  | _ => true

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

/-- A prefix ends exactly at its count, even when the caller supplies that count. -/
def windowBefore (start count next : Arg) : Bool :=
  decide (start = .lit 0 ∧ count = next) || match start, count, next with
  | .lit a, .lit n, .lit b => decide (a.toNat + n.toNat ≤ b.toNat)
  | _, _, _ => false

def windowsApart : Option CallWindow → Option CallWindow → Bool
  | some a, some b => decide (a.count = .lit 0 ∨ b.count = .lit 0) ||
    windowBefore a.start a.count b.start || windowBefore b.start b.count a.start
  | _, _ => false

/-- The second window's start check already validates the whole prefix.
    Only a non-prefix can supply this check, so two windows never rely on each other. -/
def CallWindow.needsBounds (w : CallWindow) (args : List Nat) (windows : List CallWindow) : Bool :=
  if w.start != .lit 0 then true else
    match args[w.position]? with
    | none => true
    | some parent => !windows.any fun v =>
      args[v.position]? == some parent && v.start == w.count && v.start != .lit 0

structure WindowActual where
  slot : Nat
  formal : Ty
  window : Option CallWindow

/-- Repeated byte views must share read access or have disjoint half-open ranges.
    The body check separately certifies repeated scalar inputs. -/
def WindowActual.compatible (a b : WindowActual) : Bool :=
  a.slot != b.slot || (a.formal.isScalar && b.formal.isScalar) || (a.formal.isByteView && b.formal.isByteView &&
    ((a.formal == .bytes && b.formal == .bytes) || windowsApart a.window b.window))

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

private def resolveCall (p : Program) (scope : ProcedureScope) (d : Proc) (spec : String) (names : List String)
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
  if callee.floatFamily then
    let [Ty.fp precision] := types | throw s!"'{name}' requires one concrete f32 or f64 argument"
    return .call (callee.floatInstanceName precision) [] indices windows
  return .call callee.name types indices windows

private def wordBin : String → Option Bin
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "mulhi" => some .mulHi
  | "xor" => some .xor | "shl" => some .shl | "shr" => some .shr | "and" => some .band | "or" => some .bor | _ => none

private def wordCmp : String → Option Cmp
  | "eq" => some .eq | "lt" => some .lt | "le" => some .le | _ => none

private def floatSlot (d : Proc) (name : String) : Result (Nat × IEEE.Precision) :=
  withNamedSlot d name fun i slot => do
    let .fp prec := slot.ty | throw s!"'{name}' must have type f32 or f64"
    return (i,prec)

/-- Share the ordinary slot namespace, refusal targets and ownership checker. -/
private def resolveScalar (d : Proc) (name dst : String) (args : List String) : Result Op := do
  if name == "fp.bits" then
    let [a] := args | throw "fp.bits expects one floating operand"
    let (i,p) ← floatSlot d a
    return .scalar (← typedSlot d dst .word) (.bits p i)
  let (i,p) ← floatSlot d dst
  let r := fun n => typedSlot d n (.fp p)
  let instr ← match name, args with
    | "fp.from_bits", [a] => pure (.fromBits p (← wordArg d a))
    | "fp.of_word", [a] => pure (.ofWord p (← wordArg d a))
    | "fp.convert", [a] => do
      let (j,q) ← floatSlot d a
      if p == q then throw "fp.convert requires two different precisions"
      pure (.convert q p j)
    | "fp.neg", [a] => pure (.neg p (← r a))
    | "fp.sqrt", [a] => pure (.sqrt p (← r a))
    | "fp.add", [a,b] => pure (.binary p .add (← r a) (← r b))
    | "fp.sub", [a,b] => pure (.binary p .sub (← r a) (← r b))
    | "fp.mul", [a,b] => pure (.binary p .mul (← r a) (← r b))
    | "fp.div", [a,b] => pure (.binary p .div (← r a) (← r b))
    | "fp.fma", [a,b,c] => pure (.fma p (← r a) (← r b) (← r c))
    | _, _ => throw s!"unknown or malformed scalar instruction '{name}'"
  return .scalar i instr

private def resolveOp (p : Program) (scope : ProcedureScope) (d : Proc) (words : List String) (callTypes : Option (List Ty)) : Result Op := do
  let i := slotIndex d
  let w := wordArg d
  let dst := fun n => typedSlot d n .word
  let byteView := fun n => do
    let j ← i n
    unless (slotAt d j).ty.isByteView do throw s!"'{n}' is not a byte view"
    pure j
  let buffer := fun n => do let j ← i n; let _ ← bufferElem d j; pure j
  let readableBuffer := fun n => do
    let src ← i n
    match (slotAt d src).ty with
    | .buf elem | .ref (.buf elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not a buffer or a reference to one"
  let indexed := fun n => do let j ← i n; let _ ← slotsElem d j; pure j
  let readableSlots := fun n => do
    let src ← i n
    match (slotAt d src).ty with
    | .slots elem | .ref (.slots elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not indexed storage or a reference to it"
  let malformed : Result Op := throw s!"unknown or malformed instruction '{String.intercalate " " words}'"
  if let name :: target :: args := words then
    if name.startsWith "fp." then return ← resolveScalar d name target args
  match words with
  | ["set", x, a] => return .set (← dst x) (← w a)
  | ["clz", x, a] => return .countZeros .high (← dst x) (← w a)
  | ["ctz", x, a] => return .countZeros .low (← dst x) (← w a)
  | ["sext", x, a, bits] => return .bin (.ashr (← WordWidth.parseBits bits)) (← dst x) (← w a) (.lit 0)
  | ["sar", x, a, count, bits] => return .bin (.ashr (← WordWidth.parseBits bits)) (← dst x) (← w a) (← w count)
  | ["divmod", q, r, a, b] =>
    if q == r then throw "divmod requires two distinct result slots"
    return .divmod (← dst q) (← dst r) (← w a) (← w b)
  | ["move", a, b] =>
    let src ← i a; let target ← i b
    if src == target then throw "a move needs distinct slots"
    if (slotAt d src).ty.isBorrowed then throw "borrowed values cannot be moved"
    expectTy (slotAt d target) (slotAt d src).ty
    return .move src target
  | ["drop", name] =>
    let src ← i name
    if (slotAt d src).ty.isBorrowed && src < d.args.length && (slotAt d src).loanFrom.isNone then
      throw "a borrowed parameter cannot be dropped"
    return .drop src
  | "pack" :: name :: names => let r ← i name; return .pack r (← fieldsFor p d r names)
  | "unpack" :: name :: names => let r ← i name; return .unpack r (← fieldsFor p d r names)
  | "call" :: spec :: names => resolveCall p scope d spec names callTypes
  | ["owner.new", a, b] => return .alloc (← typedSlot d a .owner) (← w b)
  | ["owner.grow", a, b] => return .reserve (← typedSlot d a .owner) (← w b)
  | "owner.from" :: target :: values => return .fromWords (← typedSlot d target .owner) (← values.mapM w)
  | ["owner.store", a, b, c] => return .store (← typedSlot d a .owner) (← w b) (← w c)
  | ["owner.load", a, b, c] => return .load (← dst a) (← typedSlot d b .owner) (← w c)
  | ["owner.len", a, b] => return .len (← dst a) (← typedSlot d b .owner)
  | ["ref.local", a, b] =>
    let src ← i b
    return .borrowLocal (← localRef d a (slotAt d src).ty) src
  | ["ref.field", a, b, field] =>
    let src ← i b
    let .named name args ← refElem d src | throw "ref.field requires a reference to a record"
    let record ← findRecord p name
    if record.isHostOwned then throw s!"opaque host type '{name}' has no projected fields"
    unless record.canReadFieldFrom (some d.origin) field do
      throw s!"record '{name}' is private to its module"
    let fields := record.fieldsAt args
    let some index := fields.findIdx? (·.name == field) | throw s!"'{name}' has no field '{field}'"
    return .borrowField (← localRef d a fields[index]!.ty) src index
  | ["ref.word", a, b] => return .readRef (← dst a) (← typedSlot d b (.ref .word))
  | ["ref.len", a, b] => return .len (← dst a) (← typedSlot d b (.ref .owner))
  | ["ref.load", a, b, index] => return .load (← dst a) (← typedSlot d b (.ref .owner)) (← w index)
  | [op@"ref.cmp", out, left, right] | [op@"ref.eq", out, left, right] =>
    let l ← i left; let t ← refElem d l
    if op == "ref.cmp" then requireOrder p d t else requireKey p d t
    return .relateRefs (if op == "ref.eq" then .equal else .compare) (← dst out) l (← typedSlot d right (.ref t))
  | ["span.open", a, b, start, count] =>
    let view ← typedSlot d a .span
    let src ← i b
    if view < d.args.length then throw "a borrowed parameter cannot be rebound"
    unless [.owner, .span, .ref .owner].contains (slotAt d src).ty do throw "span.open requires an owner or span"
    return .openSpan view src (← w start) (← w count)
  | ["span.len", a, b] => return .len (← dst a) (← typedSlot d b .span)
  | ["span.load", a, b, c] => return .load (← dst a) (← typedSlot d b .span) (← w c)
  | ["bytes.len", a, b] => return .len (← dst a) (← byteView b)
  | ["bytes.load", a, b, c] => return .byteLoad (← dst a) (← byteView b) (← w c) .u8
  | ["bytes.read", a, b, c, layout] =>
    return .byteLoad (← dst a) (← byteView b) (← w c) (← ByteLayout.parse layout)
  | ["bytes.store", a, b, c] => return .byteStore (← typedSlot d a .mutbytes) (← w b) (← w c) .u8
  | ["bytes.write", a, b, layout, c] =>
    return .byteStore (← typedSlot d a .mutbytes) (← w b) (← w c) (← ByteLayout.parse layout)
  | ["buffer.init", a, b] => return .init (← buffer a) (← w b)
  | ["buffer.reserve", a, b] => return .reserve (← buffer a) (← w b)
  | ["buffer.len", a, b] => return .len (← dst a) (← readableBuffer b).1
  | ["buffer.capacity", a, b] => return .capacity (← dst a) (← readableBuffer b).1
  | ["slice.open", a, b, start, count] =>
    let src ← i b
    let elem ← match (slotAt d src).ty with
      | .buf t | .ref (.buf t) | .compact t | .ref (.compact t) | .slice t => pure t
      | _ => throw "slice.open requires a buffer, compaction cursor, borrowed buffer or cursor, or slice"
    return .openSlice (← loanTarget d a (.slice elem)) src (← w start) (← w count)
  | ["slice.len", a, b] =>
    let src ← i b
    unless ((slotAt d src).ty matches .slice _) do throw "slice.len requires a slice"
    return .len (← dst a) src
  | ["slice.get", a, b, index] =>
    let src ← i b
    let .slice elem := (slotAt d src).ty | throw "slice.get requires a slice"
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["buffer.borrow", a, b, index] =>
    let (src, elem) ← readableBuffer b
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["compact.len", out, source] =>
    let src ← i source
    match (slotAt d src).ty with
    | .compact _ | .ref (.compact _) => return .len (← dst out) src
    | _ => throw "compact.len requires a compaction cursor or a reference to one"
  | ["compact.open", dst, src] =>
    let b ← buffer src
    return .compactOpen (← typedSlot d dst (.compact (← bufferElem d b))) b (.lit 0)
  | ["compact.open", dst, src, start] =>
    let b ← buffer src
    return .compactOpen (← typedSlot d dst (.compact (← bufferElem d b))) b (← w start)
  | ["compact.close", dst, src] =>
    let c ← i src
    return .compactClose (← typedSlot d dst (.buf (← compactElem d c))) c
  | [op@"compact.next", src, item] | [op@"compact.next_back", src, item] | [op@"compact.keep", src, item] =>
    let c ← i src
    let j ← typedSlot d item (← compactElem d c)
    if op == "compact.keep" then return .compactKeep c j
    return if op == "compact.next_back" then .compactNextBack c j else .compactNext c j
  | ["compact.last", dst, src] =>
    let c ← i src
    return .compactLast (← localRef d dst (← compactElem d c)) c
  | ["buffer.put", a, b] => let j ← i a; return .put j (← typedSlot d b (← bufferElem d j))
  | ["buffer.take", a, b] => let j ← i a; return .take j (← typedSlot d b (← bufferElem d j))
  | ["buffer.exchange", a, index, value] =>
    let j ← buffer a
    return .exchange j (← w index) (← typedSlot d value (← bufferElem d j))
  | ["buffer.swap", a, left, right] => return .swap (← buffer a) (← w left) (← w right)
  | ["buffer.release_empty", a] => return .releaseEmpty (← buffer a)
  | ["slots.init", a, b] => return .sinit (← indexed a) (← w b)
  | ["slots.reserve", a, b] => return .reserve (← indexed a) (← w b)
  | ["slots.len", a, b] => return .slen (← dst a) (← readableSlots b).1
  | ["slots.mask", a, b, start] => return .smask (← dst a) (← readableSlots b).1 (← w start)
  | ["slots.find", a, b, start, limit] => return .sfind (← dst a) (← readableSlots b).1 (← w start) (← w limit)
  | ["slots.capacity", a, b] => return .scap (← dst a) (← readableSlots b).1
  | ["slots.has", a, b] => return .shas (← readableSlots a).1 (← w b)
  | ["slots.borrow", a, b, index] =>
    let (src, elem) ← readableSlots b
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["slots.put", a, b, c] => let j ← i a; return .sput j (← w b) (← typedSlot d c (← slotsElem d j))
  | ["slots.take", a, b, c] => let j ← i a; return .stake j (← w b) (← typedSlot d c (← slotsElem d j))
  | ["slots.release_empty", a] => return .releaseEmpty (← indexed a)
  | ["slots.move", source, srcIndex, target, dstIndex] =>
    let src ← indexed source; let dst ← indexed target
    expectTy (slotAt d dst) (slotAt d src).ty
    return .smove src (← w srcIndex) dst (← w dstIndex)
  | ["ref.hash", a, b] =>
    let src ← i b; requireKey p d (← refElem d src)
    return .hashRef (← dst a) src
  | ["value.hash", a, b] =>
    let j ← i b; requireKey p d (slotAt d j).ty
    return .hash (← dst a) j
  | ["value.eq", a, b] =>
    let j ← i a; let t := (slotAt d j).ty; requireKey p d t
    return .equal j (← typedSlot d b t)
  | ["value.cmp", out, a, b] =>
    let j ← i a; let t := (slotAt d j).ty; requireKey p d t
    let k ← typedSlot d b t
    if t == .word then return .bin .order (← dst out) (.reg j) (.reg k)
    return .compareKeys (← dst out) j k
  | [fn, x, a, b, yes, no] =>
    let ["select", cmp] := fn.splitOn "." | malformed
    let some op := wordCmp cmp | malformed
    return .select op (← dst x) (← w a) (← w b) (← w yes) (← w no)
  | [fn, x, a, b] =>
    let some op := wordBin fn | malformed
    return .bin op (← dst x) (← w a) (← w b)
  | [fn, a, b] =>
    let some op := wordCmp fn | malformed
    return .cmp op (← w a) (← w b)
  | _ => malformed

def Check.resolveLine (p : Program) (scope : ProcedureScope) (d : Proc) (sourceSize pc : Nat) (line : Line) : Result Instr := do
  let label := fun (s : String) =>
    (d.labels.lookup s).elim (.error s!"unknown label '{s}'") (pure : Nat → Result Nat)
  let next : Result Nat := if pc+1 < sourceSize then pure (pc+1) else throw "control falls off the end of the procedure"
  match line.words with
  | ["return", "ok"] => return .ret true
  | ["return", "err"] => return .ret false
  | ["fault"] => return .fault
  | ["jump", target] => return .jump (← label target)
  | ws =>
    let (words, suffix) := ws.span (fun s => s != "->" && s != "else")
    let op ← match line.literalTable with
      | some table => do
        let ["table.lookup", index] := words | throw "expected an indexed literal lookup"
        table.check
        pure (.lookup (← typedSlot d index .word) table)
      | none => resolveOp p scope d words line.resolvedCall
    match suffix with
    | [] =>
      if op.mayFail then throw "a fallible operation requires a failure edge"
      let n ← next; return .step op n n
    | ["->", yes, no] =>
      unless op.mayFail do throw "an infallible operation cannot branch"
      return .step op (← label yes) (← label no)
    | ["else", no] =>
      unless op.mayFail do throw "an infallible operation cannot branch"
      return .step op (← next) (← label no)
    | _ => throw "expected '-> success failure' or 'else failure'"

def Check.checkDeclarations (p : Program) : Result (List Record) := do
  let records ← checkRecords p
  for d in p.procs do
    if let some spec := d.byteMap then atSource d.location (spec.checkMapper p)
    atSource d.location (checkDecl p d)
    for s in d.slots do
      let validate := match s.ty with
        | .span | .bytes | .mutbytes => pure ()
        | .ref t | .slice t => validTy p d.params false t
        | t => validTy p d.params true t
      atSource (s.location.getD d.location) validate
  return records

end Vive.Values
