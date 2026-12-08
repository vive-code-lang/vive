import Vive.Core.StagedResults

namespace Vive.Core.ValueInputs

private def incoming (name : String) := s!"(value input {name})"
private def copySlot (name : String) := s!"(value copy {name})"

private structure Finder (α : Type) where
  get : String → α

/-- Look up a batch of names in declaration order, even before uniqueness is checked. -/
private abbrev lookupBy (key : α → String) (items : List α) : Finder (Option α) :=
  ⟨fun name => items.find? (fun item => key item == name)⟩

private def preparedLookup (key : α → String) (items : List α) : Finder (Option α) :=
  let slots := items.foldr (fun item (m : Std.HashMap String α) => m.insert (key item) item) {}
  ⟨fun name => slots[name]?⟩

@[csimp] private theorem lookupBy_eq : @lookupBy = @preparedLookup := by
  funext α key items
  unfold lookupBy preparedLookup
  congr 1
  funext name
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    cases (key item == name) <;> simp [ih]

private abbrev membership (xs : List String) : Finder Bool := ⟨xs.contains⟩

private def preparedMembership (xs : List String) : Finder Bool :=
  let names := Std.HashSet.ofList xs
  ⟨names.contains⟩

@[csimp] private theorem membership_eq : membership = preparedMembership := by
  funext xs
  unfold membership preparedMembership
  congr 1
  funext n
  apply Bool.eq_iff_iff.mpr
  simp [Std.HashSet.contains_ofList]

/-- Give each new value binding private storage. Labels skip the entry copies on a back edge. -/
def copyInputs (d : Proc) (names : List String) : Result Proc := do
  let mut copies : Array Slot := #[]
  let mut init : Array Line := #[]
  let lookup := lookupBy (·.name) d.args
  for name in names do
    let some arg := lookup.get name | throw s!"unknown value parameter '{name}'"
    unless arg.live do throw s!"value parameter '{name}' must be live"
    copies := copies.push { arg with name := copySlot name, live := false }
    init := init.push { location := d.location, content := ["dup", name, incoming name] }
  let retain := fun (exits : List String) =>
    let kept := membership exits
    exits ++ names.filter (!kept.get ·)
  return { d with
    locals := d.locals ++ copies.toList
    body := init ++ d.body
    labels := d.labels.map fun (label, pc) => (label, pc + init.size)
    yes := retain d.yes
    no := retain d.no }

def expand (d : Proc) : Result Proc := do
  let d ← StagedResults.expand d
  if d.valueInputs.isEmpty then return d
  if d.nativeLeaf.isSome then throw "a value parameter requires a checked procedure body"
  let reserved := fun (s : String) => "(value input ".isPrefixOf s || "(value copy ".isPrefixOf s
  if d.slots.any (fun s => reserved s.name) || d.body.any (fun l => l.words.any reserved) then
    throw "reserved value parameter name in procedure"
  copyInputs d d.valueInputs

private def hasCopies (d : Proc) :=
  (d.nativeLeaf matches some (.linked _)) || d.valueInputs.all fun name =>
    let slot := copySlot name
    d.locals.any (·.name == slot)

/-- A reified body supplies the private entry copies in its existing
    locals. A linked worker implements the same calling convention.
    An authored body presented for rechecking still needs expansion. -/
def recheck (d : Proc) : Result Proc :=
  if hasCopies d then StagedResults.expand d else expand d

/-- Authored bindings have already been expanded when the checker adds fresh child bounds. -/
def addGenerated (d : Proc) (names : List String) : Result Proc :=
  copyInputs {d with valueInputs := d.valueInputs ++ names} names

def formalName (values staged : List String) (name : String) :=
  if values.contains name then incoming name
  else if staged.contains name then StagedResults.destination name
  else name

def workingName? (values staged : List String) (slot : String) :=
  (values.find? (fun name => copySlot name == slot)).orElse fun _ =>
    staged.find? (fun name => StagedResults.workingSlot name == slot)

private structure Names where
  value : String → Bool
  staged : String → Bool
  formal : String → String
  local? : String → Option String

private abbrev names (values staged : List String) : Names :=
  ⟨values.contains, staged.contains, formalName values staged, workingName? values staged⟩

private def preparedNames (values staged : List String) : Names :=
  let v := membership values
  let s := membership staged
  let copies := lookupBy copySlot values
  let slots := lookupBy StagedResults.workingSlot staged
  { value := v.get, staged := s.get
    formal := fun n => if v.get n then incoming n else if s.get n then StagedResults.destination n else n
    local? := fun n => (copies.get n).orElse fun _ => slots.get n }

@[csimp] private theorem names_eq : names = preparedNames := rfl

/-- A body-visible result destination has no retained input word. Check
    private metadata supplied on a declaration, including reified bindings. -/
def validStaging (d : Proc) : Bool :=
  let values := d.valueInputs
  let staged := d.stagedResults
  staged.isEmpty || d.args.all fun s =>
    if staged.contains s.name && !values.contains s.name then
      !(s.binding matches some (.value _)) &&
        (values.isEmpty || !values.contains (StagedResults.destination s.name))
    else true

/-- Names in the public slot order after private bindings become visible. -/
def workingNames (d : Proc) :=
  let ns := names d.valueInputs d.stagedResults
  d.args.map (fun s => ns.formal s.name) ++
    d.locals.map (fun s => (ns.local? s.name).getD s.name)

/-- Only the body's slot lookup sees the private copies under their source names.
    Declaration projection and calls use the original public formal names. -/
def bodyScope (d : Proc) : Proc := Id.run do
  if d.valueInputs.isEmpty && d.stagedResults.isEmpty then return d
  let ns := names d.valueInputs d.stagedResults
  let formal := ns.formal
  let locals := d.locals.map fun s =>
    match ns.local? s.name with
    | some name => { s with name }
    | none => s
  return { d with
    args := d.args.map (fun s =>
      let binding := if ns.value s.name then some (.value s.name)
        else if ns.staged s.name then some (.result s.name) else s.binding
      {s with name := formal s.name, binding})
    locals
    yes := d.yes.map formal
    no := d.no.map formal }

/-- The caller's retained word sits outside the body-visible copies. -/
def retained (d : Proc) (i : Nat) := d.args[i]?.any fun s =>
  (s.binding matches some (.value _)) || d.valueInputs.contains s.name

/-- Omitted operands bind a prefix of source formals. Child-to-child
    forwarding binds that prefix before expansion. In a lowered child
    worker the first physical slots are the shared owner and coordinates,
    so the ordinary prefix available for implicit binding is empty. -/
def bindings (d : Proc) : List String :=
  if d.childWindows.isEmpty then d.args.map fun s => (s.binding.map FormalBinding.name).getD s.name
  else []

end Vive.Core.ValueInputs
