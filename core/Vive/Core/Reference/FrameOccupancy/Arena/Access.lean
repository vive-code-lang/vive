-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Frame

namespace Vive.Core.Reference.Ownership.Arena
open Machine Destination

private def pool (tags : Tags) (t : Ty) (m : Memory) (id : Nat) :
    Result {xs : Cells // Opened tags t m id xs} :=
  if ok : tags id = t then
    match found : m.arenas[id]? with
    | none => .error "arena is closed"
    | some xs => .ok ⟨xs,found,ok⟩
  else .error "different arena element type"

private def parent (s : Slots) (view : Nat) :
    Result {id : Nat // liveAt s view = .ok (.reference (.opaque "destinations" id))} :=
  match read : liveAt s view with
  | .ok (.reference (.opaque label id)) =>
    if eq : label = "destinations" then .ok ⟨id,by rw [eq]⟩
    else .error "expected arena reference"
  | _ => .error "missing arena reference"

private def settlement (tags : Tags) (t : Ty) (s : Slots) (m : Memory) (view slot : Nat) :
    Result (PLift (∃ id xs, Opened tags t m id xs ∧ Ticket s view slot id xs)) := do
  let id ← parent s view
  let xs ← pool tags t m id.val
  match read : s[slot]! with
  | some (.word w) =>
    match held : xs.val[w.toNat]? with
    | some .reserved => return ⟨⟨_,_,xs.property,id.property,w,read,held⟩⟩
    | _ => throw "ticket does not select a reserved cell"
  | _ => throw "missing ticket"

private def finished (cell : Cell Value) : Bool := !(cell matches .reserved)

/-- Verify only the dynamic preconditions on an observed instruction.
    This is a proof procedure. Reference settlement itself is unchecked. -/
def checkAccess (tags : Tags) (t : Ty) (s : Slots) (m : Memory) (op : Operation) :
    Result (PLift (Access tags t s m op)) := do
  match op with
  | .prepare .. => return ⟨.prepare⟩
  | .claim _ view _ =>
    let id ← parent s view
    let xs ← pool tags t m id.val
    return ⟨.claim xs.property id.property⟩
  | .fill view ticket _ =>
    let held ← settlement tags t s m view ticket
    return ⟨by obtain ⟨_,_,hit,word⟩ := held.down; exact .fill hit word⟩
  | .cancel view ticket =>
    let held ← settlement tags t s m view ticket
    return ⟨by obtain ⟨_,_,hit,word⟩ := held.down; exact .cancel hit word⟩
  | .finish _ src =>
    match read : liveAt s src with
    | .ok (.opaque label id) =>
      if eq : label = "destinations" then
        let xs ← pool tags t m id
        if settled : xs.val.all finished then
          return ⟨.finish xs.property (by rw [read,eq]) (by
            intro left
            obtain ⟨i,present⟩ := Array.mem_iff_getElem?.mp left
            obtain ⟨inside,cell⟩ := Array.getElem?_eq_some_iff.mp present
            have impossible := Array.all_eq_true.mp settled i inside
            rw [cell] at impossible
            contradiction)⟩
        throw "arena still has an outstanding ticket"
      throw "expected arena"
    | _ => throw "missing arena"

def checkFrame (tags : Tags) (f : Frame) (m : Memory) : Result (PLift (Requires tags f m)) := do
  if ordinary : !(f.proc.code[f.pc]? matches some (.step (.destination _) ..)) then
    return ⟨by intro _ _ _ given; rw [given] at ordinary; contradiction⟩
  match hit : f.proc.code[f.pc]? with
  | some (.step (.destination op) _ _) =>
    let ok ← (checkAccess tags (element f.proc.decl op) f.slots m op).mapError fun why =>
      s!"{f.proc.decl.name}:{f.pc}: {why}"
    return ⟨by intro _ _ _ given; cases hit.symm.trans given; exact ok.down⟩
  | _ => throw "expected arena instruction"

end Vive.Core.Reference.Ownership.Arena
