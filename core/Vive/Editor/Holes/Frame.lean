-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Check.PlaceState
import Vive.Core.IR.CaseFields
import Vive.Core.ScalarInputs.Forwarding
import Vive.Editor.Properties
import Vive.Identifier.Qualified
import Vive.Model.Encoding
import Vive.Source.Syntax
import Vive.Surface.Spelling
import Vive.Surface.Intrinsic.Values

/-! Local completions use the checked places and exit obligations
    at the marker. They do not need to load or inspect other workers. -/
namespace Vive.Editor.Holes
open Core

/-- Resolved operations the lexical scope runs after writing a payload. -/
structure Closing where
  yes : Array Op := #[]
  no : Array Op := #[]

structure Frame where
  src : Program
  worker : CheckedProc
  pc : Nat
  body : Proc
  live : Check.Live
  held : IR.Grants
  slots : Array Slot
  available : List (String × Nat)
  tasks : List (String × Source.TaskObservation)
  labels : Std.HashMap String String
  places : Option Check.Places
  loans : Check.PlaceLoans
  closing : Closing
  exits : Option Bool
  destinations : List Nat
  names : Check.LoanNames body := {}
  plan : Thunk {p : Check.ReturnPlan // p = Check.returnPlan body} :=
    deferredIndex fun _ => ⟨_,rfl⟩

def Frame.transfer (f : Frame) (op : Op) : Result (Check.Live × Check.Live) := do
  let scope : Check.TransferScope := {program := f.src, decl := f.body, names := f.names, slot := fun i => f.slots[i]!}
  if let some ps := f.places then Check.checkPlaceAccess scope f.pc ps f.live f.loans op
  Check.transfer scope f.pc (SlotState.hasLoan f.live) f.live op

private def Frame.withTemps (f : Frame) (slots : Array Slot) : Frame :=
  let body := {f.body with locals := f.body.locals ++ slots.toList}
  {f with body, names := {}, plan := deferredIndex fun _ => ⟨_,rfl⟩
          slots := f.slots ++ slots, live := f.live ++ Array.replicate slots.size SlotState.vacant}

private def Frame.apply (f : Frame) (op : Op) : Result Frame := do
  let (live,_) ← f.transfer op
  return {f with live, loans := f.loans.after f.places f.slots f.live live op}

/-- Stage value reads and shared loans in private slots in source order. -/
def Frame.stageInputs? (f : Frame) (inputs : Array (Nat × Ty)) : Option Frame := do
  if inputs.isEmpty then return f
  let mut copies : Array Slot := #[]
  let mut reads : Array Op := #[]
  let mut borrowed := []
  for (i,ty) in inputs do
    let k := f.slots.size + copies.size
    let path : PlacePath := {indirect := f.slots[i]!.ty matches .ref _}
    let derivedForget := if ty.isScalar then none else ty.useParams f.src.records .forget
    copies := copies.push {name := s!"#copy{k}", ty, derivedForget}
    if ty matches .ref _ then borrowed := k :: borrowed
    reads := reads.push (if ty matches .ref _ then .borrow k i path else .readPlace k i ty path)
  let frame ← (reads.foldlM Frame.apply (f.withTemps copies)).toOption
  if borrowed.isEmpty then return frame
  let close := #[Op.endLoans borrowed]
  return {frame with closing := ⟨close ++ f.closing.yes,close ++ f.closing.no⟩}

def Frame.finish (f : Frame) (live : Check.Live) (exit? : Option Bool) : Result Unit := do
  let some ok := exit? | return ()
  let expected := if ok then f.body.capabilities.yes else f.body.capabilities.no
  unless Standard.rules.fits f.held.model expected.model do throw "protocol grants do not match this exit"
  let actions := if ok then f.closing.yes else f.closing.no
  let mut live := live
  unless actions.isEmpty do
    let frame := {f with live, loans := Check.PlaceLoans.ofState f.places f.slots live}
    live := (← actions.foldlM Frame.apply frame).live
  Check.checkReturn f.body live ok f.src.records f.plan.get f.names

/-- Await consumes a live ticket. A payload publishes all results.
    A standalone await must be able to drop every result. -/
def Frame.awaits (f : Frame) (standalone : Bool) : List String :=
  let operands := Thunk.mk fun _ => Check.OperandScope.ofProc f.body
  f.tasks.filterMap fun (name,task) => do
    guard (standalone || (!task.results.isEmpty && task.results.length == f.destinations.length))
    let ticket ← (operands.get.index task.ticket).toOption
    let mut next ← (f.apply (.unpack ticket [])).toOption
    for (slot,i) in task.results.zipIdx do
      let src ← (operands.get.index slot).toOption
      let ty := f.slots[src]!.ty
      let op ← if standalone then do
        guard (Ty.dropParams f.src.records ty == some [])
        pure (Op.drop src)
      else do
        let dst := f.destinations[i]!
        guard (ty == f.slots[dst]!.ty && !f.worker.decl.requiredReadOnly.contains dst)
        pure (if ty.isScalar then Op.readPlace dst src ty {} else .move src dst)
      next ← (next.apply op).toOption
    guard (next.finish next.live next.exits).isOk
    return "await " ++ Surface.spellName name

/-- The first literal supplies the default for a tuple component. -/
def integerLiterals (lo hi : Int) : List Int :=
  if lo ≤ 0 && 1 ≤ hi then [0,1] else [max lo (min hi 0)]

private def scalarLiterals (dst : Nat) (ty : Ty) : List (String × Op) := Id.run do
  if let some d := ty.intDomain? then
    return (integerLiterals d.lo d.hi).map fun n =>
      let op := if ty == .word then Op.set dst (.lit (intWord n))
        else .scalar dst (.integer ⟨.set,d.rep,d⟩ (.lit (intWord n)) (.lit 0))
      (toString n,op)
  if let .fp p := ty then return [("0.0",.scalar dst (.fromBits p (.lit 0)))]
  if ty == .boolean then return [("false",.scalar dst (.boolSet false)),("true",.scalar dst (.boolSet true))]
  return []

def Frame.write? (f : Frame) (dst : Nat) (op : Op) : Option Check.Live := do
  guard (!f.worker.decl.requiredReadOnly.contains dst)
  (f.transfer op).toOption.map Prod.fst

private def literalTuple? (f : Frame) : Option String := do
  let mut live := f.live
  let mut values := #[]
  for dst in f.destinations do
    let (text,op) ← (scalarLiterals dst f.slots[dst]!.ty).head?
    live ← ({f with live} : Frame).write? dst op
    values := values.push text
  let first ← values[0]?
  guard (f.finish live f.exits).isOk
  let text := if values.all (· == first) then ".." ++ first else String.intercalate ", " values.toList
  return text

/-- Check each transfer. Several ways of producing a scalar can
    leave the same frame, so their exit check has the same answer. -/
private def Frame.accept (f : Frame) (dst : Nat)
    (options : Array (String × Option Op)) : Array String := Id.run do
  let mut previous : Option (Check.Live × Bool) := none
  let mut chosen := #[]
  for (text,op) in options do
    let some state := op.elim (some f.live) (f.write? dst) | continue
    if f.exits.isSome then
      let accepted := if let some (_,ok) := previous.filter (·.1 == state) then ok
        else (f.finish state f.exits).isOk
      previous := some (state,accepted)
      unless accepted do continue
    chosen := chosen.push text
  return chosen

/-- Try the named input first. Without a named match, a second
    admissible input makes the selection ambiguous. -/
@[specialize] def select (name : String) (choices : List (String × α))
    (bind? : α → Option β) : Option (String × β) := do
  if let some value := choices.findSome? (fun (key,a) => if key == name then bind? a else none) then
    return (name,value)
  let mut only := none
  for (key,a) in choices do
    if let some value := bind? a then
      if only.isSome then failure
      only := some (key,value)
  only

/-- A copy can depend on parameters fixed to numeric types by the header. -/
private def Frame.copyable (f : Frame) (ty : Ty) :=
  (Ty.useParams f.src.records .duplicate ty).any fun ps =>
    ps.all fun n => ScalarInputs.scalarType f.body (.var n)

/-- Packing consumes every field. Stage reads in fresh slots so
    only explicit moves consume the original inputs. -/
private def Frame.construct? (f : Frame) (dst : Nat)
    (tag : Option (String × Nat)) (fields : List Field) : Option String := do
  let mut copies : Array (Nat × Ty) := #[]
  let mut operands : Array Nat := #[]
  let mut written := #[]
  let mut forward := 0
  for field in fields do
    let label := Identifier.short field.name
    let (name,i,copy) ← select label f.available fun i => do
      let slot := f.slots[i]!
      guard (slot.ty.referent == field.ty)
      if ScalarInputs.scalarType f.body field.ty then return (i,true)
      let readOnly := slot.ty.isBorrowed || f.worker.decl.requiredReadOnly.contains i
      if (readOnly || (slot.binding matches some (.edit _))) && f.copyable field.ty then return (i,true)
      guard (!readOnly && i != dst && !operands.contains i)
      return (i,false)
    if copy then
      operands := operands.push (f.slots.size + copies.size)
      copies := copies.push (i,field.ty)
      written := written.push (Surface.spellPlace name)
      forward := if name == label then forward + 1 else 0
    else
      operands := operands.push i
      written := written.push ("move " ++ Surface.spellPlace name)
      forward := 0
  let frame ← f.stageInputs? copies
  let op := match tag with
    | none => Op.pack dst operands.toList
    | some (_,i) => Op.inject dst i operands.toList
  let live ← frame.write? dst op
  guard (f.finish live f.exits).isOk
  if forward > 1 then written := (written.extract 0 (written.size - forward)).push ".."
  return tag.elim "." Prod.fst ++ "(" ++ String.intercalate ", " written.toList ++ ")"

private def Frame.constructors (f : Frame) (dst : Nat) (ty : Ty) (family : String → String) : Array String := Id.run do
  let .named name args := ty | return #[]
  let some record := f.src.records.find? (·.name == name) | return #[]
  unless record.canOpenAt f.body.layoutSite do return #[]
  if record.cases.isEmpty then
    return (f.construct? dst none (record.fieldsAt args)).toArray
  let mut results := #[]
  for ((tag,arm),i) in (record.casesAt args).zipIdx do
    let target := if Surface.validName tag && !Surface.valueIntrinsic tag then tag else
      Surface.spellPlace (family name) ++ "." ++ Surface.spellName tag
    if let some text := f.construct? dst (some (target,i)) (arm.map Prod.fst) then
      results := results.push text
  return results

private structure Member where
  name : String
  ty : Ty
  path : PlacePath

/-- Enumerate readable fields in layout order, keeping their ordinals. -/
private def Frame.children (f : Frame) (target : Ty) (parent : Member)
    (found : Array Member) : Array Member × List Member := Id.run do
  let .named name args := parent.ty | return (found,[])
  let some record := f.src.records.find? (·.name == name) | return (found,[])
  unless record.cases.isEmpty && !record.isHostOwned do return (found,[])
  let mut nested := []
  let mut found := found
  let fields := if args.isEmpty then record.fields else record.fieldsAt args
  for field in fields, k in [:fields.length] do
    if field.ty.isScalar && field.ty != target then continue
    unless record.canReadFieldAt f.body.layoutSite field.name do continue
    let path := {parent.path with fieldsRev := k :: parent.path.fieldsRev}
    let child : Member := ⟨parent.name ++ "." ++ Surface.spellName field.name,field.ty,path⟩
    found := found.push child
    if field.ty matches .named .. then nested := child :: nested
  return (found,nested)

/-- Inline products are acyclic. Follow a unique nested record, as in
    an iterator wrapping its state. -/
private def Frame.members (f : Frame) (target : Ty) (parent : Member)
    (found : Array Member := #[]) : Array Member :=
  match f.children target parent found with
  | (all,[child]) => f.members target child all
  | (all,_) => all
partial_fixpoint

/-- Borrow the field to read a property, then end the temporary loan
    before lexical cleanup. -/
private def Frame.fieldProperties (f : Frame) (dst src : Nat) (field : Member) : Array String := Id.run do
  if field.ty.isScalar then return #[]
  let loan : Slot := {name := "#property",ty := .ref field.ty}
  let properties : PropertyScope := ⟨f.src.records,f.body.origin⟩
  let names := properties.names loan.ty
  if names.isEmpty then return #[]
  let temp := f.slots.size
  let frame := f.withTemps #[loan]
  let .ok frame := frame.apply (.borrow temp src field.path) | return #[]
  let operands := Check.OperandScope.ofProc frame.body
  let mut results := #[]
  for name in names do
    let .ok op := Check.resolveReferenceOp f.src operands ["read.place",f.slots[dst]!.name,loan.name,name] | continue
    let some live := frame.write? dst op | continue
    let .ok (live,_) := ({frame with live} : Frame).transfer (.endLoans [temp]) | continue
    if (f.finish live.pop f.exits).isOk then results := results.push (field.name ++ "." ++ name)
  return results

def Frame.simple (f : Frame) (family : String → String) : Array String := Id.run do
  let awaits := (f.awaits false).toArray
  let [dst] := f.destinations | return awaits ++ (literalTuple? f).toArray
  let target := f.slots[dst]!
  let mut options := #[]
  let mut members := #[]
  let mut propertiesOfFields := #[]
  let scalar := ScalarInputs.scalarType f.body target.ty
  let reads := scalar || (!target.ty.isBorrowed && f.copyable target.ty)
  let project (name : String) (i : Nat) (path : PlacePath) : String × Option Op :=
    if reads then (name,some (Op.readPlace dst i target.ty path))
    else ("&" ++ name,some (.borrow dst i path))
  let projects := reads || (target.ty matches .ref _)
  let operands := Thunk.mk fun _ => Check.OperandScope.ofProc f.body
  let properties : PropertyScope := ⟨f.src.records,f.body.origin⟩
  for (name,i) in f.available do
    let n := Surface.spellPlace name
    let s := f.slots[i]!
    if i == dst && f.exits.isSome then options := options.push (n,none)
    else if projects && target.ty.referent == s.ty.referent then
      options := options.push (project n i {indirect := s.ty matches .ref _})
    -- A root descriptor with no parent can only supply its own origin.
    else if !projects && target.ty.isLoan && s.ty.isLoan &&
        (target.origins.all (·.contains s.name) || s.placeHome.isSome || f.live[i]! != .live) then
      if let .ok op := Check.resolveReferenceOp f.src operands.get ["borrow.place",target.name,s.name] then
        options := options.push (n,some op)
    if !scalar && i != dst && s.ty == target.ty && !s.ty.isBorrowed &&
        !f.worker.decl.requiredReadOnly.contains i then
      options := options.push ("move " ++ n,some (.move i dst))
    if target.ty == .word then
      for property in properties.names s.ty do
        if let .ok op := Check.resolveReferenceOp f.src operands.get ["read.place",target.name,s.name,property] then
          members := members.push (n ++ "." ++ property,some op)
    let .named name args := s.ty.referent | continue
    let some record := f.src.records.find? (·.name == name) | continue
    if let [field] := record.fields then
      let ty := field.ty.subst (record.params.zip args)
      if ty == target.ty && !s.name.contains '.' && !s.ty.isBorrowed && record.cases.isEmpty &&
          record.canOpenAt f.body.layoutSite && !f.worker.decl.requiredReadOnly.contains i then
        members := members.push ("move " ++ n ++ "." ++ field.name,some (.unpack i [dst]))
    if projects then
      let root : Member := ⟨n,s.ty.referent,{indirect := s.ty matches .ref _}⟩
      for field in f.members target.ty.referent root do
        if field.ty == target.ty.referent then
          members := members.push (project field.name i field.path)
        if target.ty == .word then propertiesOfFields := propertiesOfFields ++ f.fieldProperties dst i field
  for (text,op) in scalarLiterals dst target.ty do
    options := options.push (text,some op)
  return awaits ++ f.accept dst (options ++ members) ++ propertiesOfFields ++ f.constructors dst target.ty family

end Vive.Editor.Holes
