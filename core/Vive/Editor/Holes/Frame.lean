-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Check.PlaceState
import Vive.Core.IR.CaseFields
import Vive.Editor.Properties
import Vive.Identifier.Qualified
import Vive.Model.Encoding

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
  labels : Std.HashMap String String
  places : Option Check.Places
  loans : Check.PlaceLoans
  closing : Closing
  exits : Option Bool
  destinations : List Nat

def Frame.transfer (f : Frame) (op : Op) : Result (Check.Live × Check.Live) := do
  let scope : Check.TransferScope := {program := f.src, decl := f.body, slot := fun i => f.slots[i]!}
  if let some ps := f.places then Check.checkPlaceAccess scope f.pc ps f.live f.loans op
  Check.transfer scope f.pc (SlotState.hasLoan f.live) f.live op

def Frame.finish (f : Frame) (live : Check.Live) (exit? : Option Bool) : Result Unit := do
  let some ok := exit? | return ()
  let expected := if ok then f.body.capabilities.yes else f.body.capabilities.no
  unless Standard.rules.fits f.held.model expected.model do throw "protocol grants do not match this exit"
  let actions := if ok then f.closing.yes else f.closing.no
  let mut live := live
  unless actions.isEmpty do
    let mut loans := Check.PlaceLoans.ofState f.places f.slots live
    for op in actions do
      let (next,_) ← ({f with live,loans} : Frame).transfer op
      loans := loans.after f.places f.slots live next op
      live := next
  Check.checkReturn f.body live ok f.src.records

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

/-- Packing consumes every field. Stage scalar reads in fresh slots so
    only explicit moves consume the original inputs. -/
private def Frame.construct? (f : Frame) (dst : Nat)
    (tag : Option (String × Nat)) (fields : List Field) : Option String := do
  let mut copies : Array Slot := #[]
  let mut reads : Array Op := #[]
  let mut operands : Array Nat := #[]
  let mut written := #[]
  let mut forward := 0
  for field in fields do
    let label := Identifier.short field.name
    let (name,i) ← select label f.available fun i => do
      let slot := f.slots[i]!
      if field.ty.isScalar then
        guard (slot.ty.referent == field.ty)
      else
        guard (slot.ty == field.ty && !slot.ty.isBorrowed && i != dst && !operands.contains i &&
          !f.worker.decl.requiredReadOnly.contains i)
      return i
    let slot := f.slots[i]!
    if field.ty.isScalar then
      let k := f.slots.size + copies.size
      let copy : Slot := {name := s!"#copy{k}", ty := field.ty}
      copies := copies.push copy
      reads := reads.push (.readPlace k i field.ty {indirect := slot.ty matches .ref _})
      operands := operands.push k
      written := written.push name
      forward := if name == label then forward + 1 else 0
    else
      operands := operands.push i
      written := written.push ("move " ++ name)
      forward := 0
  let mut frame := f
  unless copies.isEmpty do
    let body := {f.body with locals := f.body.locals ++ copies.toList}
    frame := {f with body, slots := f.slots ++ copies, live := f.live ++ Array.replicate copies.size SlotState.vacant}
    for read in reads do
      let (live,_) ← (frame.transfer read).toOption
      frame := {frame with live}
  let op := match tag with
    | none => Op.pack dst operands.toList
    | some (_,i) => Op.inject dst i operands.toList
  let live ← frame.write? dst op
  guard (f.finish live f.exits).isOk
  if forward > 1 then written := (written.extract 0 (written.size - forward)).push ".."
  return tag.elim "." Prod.fst ++ "(" ++ String.intercalate ", " written.toList ++ ")"

private def Frame.constructors (f : Frame) (dst : Nat) (ty : Ty) : Array String := Id.run do
  let .named name args := ty | return #[]
  let some record := f.src.records.find? (·.name == name) | return #[]
  unless record.canOpenAt f.body.layoutSite do return #[]
  if record.cases.isEmpty then
    return (f.construct? dst none (record.fieldsAt args)).toArray
  let mut results := #[]
  for ((tag,arm),i) in (record.casesAt args).zipIdx do
    let fields := arm.map Prod.fst
    if let some text := f.construct? dst (some (tag,i)) fields then
      results := results.push text
  return results

def Frame.simple (f : Frame) : Array String := Id.run do
  let [dst] := f.destinations | return (literalTuple? f).toArray
  let target := f.slots[dst]!
  let mut options := #[]
  let mut members := #[]
  let project (name : String) (i : Nat) (path : PlacePath) : String × Option Op :=
    if target.ty.isScalar then (name,some (Op.readPlace dst i target.ty path))
    else ("&" ++ name,some (.borrow dst i path))
  let projects := target.ty.isScalar || (target.ty matches .ref _)
  let operands := Thunk.mk fun _ => Check.OperandScope.ofProc f.body
  let properties : PropertyScope := ⟨f.src.records,f.body.origin⟩
  for (n,i) in f.available do
    let s := f.slots[i]!
    if i == dst && f.exits.isSome then options := options.push (n,none)
    else if projects && target.ty.referent == s.ty.referent then
      options := options.push (project n i {indirect := s.ty matches .ref _})
    else if s.ty == target.ty && !s.ty.isBorrowed && !f.worker.decl.requiredReadOnly.contains i then
      options := options.push ("move " ++ n,some (.move i dst))
    if target.ty == .word then
      for property in properties.names s.ty do
        if let .ok op := Check.resolveReferenceOp f.src operands.get ["read.place",target.name,s.name,property] then
          members := members.push (n ++ "." ++ property,some op)
    let .named name args := s.ty.referent | continue
    let some record := f.src.records.find? (·.name == name) | continue
    unless projects || (record.fields matches [_]) do continue
    let fields := record.fieldsAt args
    if let [field] := fields then
      if field.ty == target.ty && !s.ty.isBorrowed && record.cases.isEmpty &&
          record.canOpenAt f.body.layoutSite && !f.worker.decl.requiredReadOnly.contains i then
        members := members.push ("move " ++ n ++ "." ++ field.name,some (.unpack i [dst]))
    if projects then
      for field in fields do
        if field.ty != target.ty.referent then continue
        let .ok (path,_) := FieldProjection.resolve f.src.records f.body.layoutSite s.ty [field.name] | continue
        members := members.push (project (n ++ "." ++ field.name) i path)
  for (text,op) in scalarLiterals dst target.ty do
    options := options.push (text,some op)
  return f.accept dst (options ++ members) ++ f.constructors dst target.ty

end Vive.Editor.Holes
