import Vive.Core.TypeLayout
import Vive.Core.Instantiation
import Vive.Core.Parallel.Site

namespace Vive.Core

/-- The materialized leaves follow declaration order. Retaining the
    declaration also distinguishes C member aliases from private fields. -/
inductive IntegralShape where
  | scalar (rep : IntRep)
  | product (record : Record) (fields : List IntegralShape)
  | array (n : Nat) (element : IntegralShape)
  deriving Inhabited

private abbrev Shapes := Std.HashMap Ty IntegralShape

/-- A concrete record may recur in many helper frames. Inspect its
    fields once, leaving fixed arrays as a count and one element shape. -/
private def IntegralShape.collect (records : String → Option Record) (t : Ty)
    (memo : Shapes) : Option (IntegralShape × Shapes) := do
  if let some d := t.intDomain? then return (.scalar d.rep,memo)
  if t == .boolean then return (.scalar IntDomain.octet.rep,memo)
  if let .array n elem := t then
    let (item,memo) ← collect records elem memo
    return (.array n item,memo)
  let .named name args := t | none
  if let some shape := memo[t]? then return (shape,memo)
  let r ← records name
  guard (TypeLayout.inlineProduct r && r.derives.contains .duplicate && r.disposer.isNone)
  let mut memo := memo
  let mut fields := []
  for f in r.fieldsAt args do
    let (field,next) ← collect records f.ty memo
    fields := field :: fields
    memo := next
  let shape := IntegralShape.product r fields.reverse
  return (shape,memo.insert t shape)
partial_fixpoint

def IntegralShape.ofType? (rs : List Record) (t : Ty) : Option IntegralShape :=
  (collect (findDecl? rs Record.name) t {}).map Prod.fst

/-- Explicit widths transform the input place. Inferred tables produce a
    fresh result at each ordinal. Both forms run their checked body on a miss. -/
def TableSpec.inferred (spec : TableSpec) := spec.width.isNone

private def checkTableFrame (d : Proc) (count : Nat) : Result Unit := do
  if d.tabulate.any (·.inferred) then
    let [index, result] := d.args | throw "tabulate requires an ordinal input and a fresh result"
    unless d.params.isEmpty && index.live && d.isFreshSuccessResult result do
      throw "tabulate requires a non-generic ordinal input and a fresh result"
    if result.ty matches .ref _ then throw "a table cannot return a reference"
    let some domain := index.ty.intDomain? | throw "tabulate requires an integer index"
    unless domain.contains 0 && domain.contains (Int.ofNat (count - 1)) do
      throw s!"tabulate index type '{index.ty.spelling}' cannot represent all {count} ordinals"
  else
    let [x] := d.args | throw "tabulate requires one in-place word argument"
    unless d.params.isEmpty && x.ty == .word && x.live && d.yes == [x.name] && d.no == [x.name] do
      throw "tabulate requires a non-generic in-place word kept live on both exits"

/-- Only the ordinal enters the graph. A shared reference inside it
    can borrow an integral value but cannot escape through a table row. -/
private def checkInitializer (p : Checked) (procs : Std.HashMap String CheckedProc)
    (record : String → Option Record) (root : CheckedProc) (count : Nat) : Result Unit := do
  TableSpec.checkCount count
  let d := root.decl
  checkTableFrame d count
  -- Check later calls first to keep diagnostic order independent of the CFG.
  let calls ← (ProcInstance.mk d.name []).reachableFrom fun inst =>
    (p.indexedCallees procs inst).map List.reverse
  let mut shapes : Shapes := {}
  for ⟨name,types⟩ in calls do
    let proc := procs[name]!
    if proc.decl.nativeLeaf.isSome then
      throw s!"tabulate cannot evaluate trusted foreign leaf '{name}'"
    let bindings := proc.decl.params.zip types
    for slot in proc.decl.slots do
      let ty := slot.ty.subst bindings
      let value := match ty with | .ref t => t | _ => ty
      let some (_,next) := IntegralShape.collect record value shapes
        | throw s!"tabulate reaches '{name}' with non-integral slot '{slot.name}': {ty.spelling}"
      shapes := next
    if Parallel.hasGate proc then
      if (← proc.reachable).any (fun | (.step .joinStart .., _) => true | _ => false) then
        throw s!"tabulate cannot evaluate runtime parallel dispatch in '{name}'"

def checkTableInitializer (p : Checked) (root : CheckedProc) (count : Nat) : Result Unit :=
  checkInitializer p p.proceduresByName (findDecl? p.records Record.name) root count

def checkTables (p : Checked) : Result Unit := do
  let procs := Thunk.mk fun _ => p.proceduresByName
  let records := Thunk.mk fun _ => Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  for proc in p.procs do
    if let some spec := proc.decl.tabulate then
      let loc := if spec.location.isEmpty then proc.decl.location else spec.location
      let name := if spec.sourceName.isEmpty then proc.decl.name else spec.sourceName
      (checkInitializer p procs.get (fun key => records.get[key]?) proc spec.count).mapError (fun e => s!"{loc}: table '{name}': {e}")

end Vive.Core
