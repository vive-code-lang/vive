-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Placements
import Vive.Compiler.Correspondence.Framed.Invocations

/-! Resolve a named call result to its formal position, the actual
    slot that receives the reply, any staging copy and the destination
    in the caller. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame (Lifetime)
open Frame.Order (Carried)

structure Delivery where
  pos : Nat
  slot : Nat
  saved : Nat
  target : Nat
  captureAt : Nat
  sendAt : Nat

namespace Delivery

private def copyAt (p : Frame.Order.Program) (first last src dst : Nat) :=
  if src = dst then first else ((List.range' first (last-first)).find? fun i =>
    match p.read i with
    | some (.step op ..) => decide (Lifetime.Copy op (.reg src) (.reg dst))
    | _ => false).getD last

def position (sig : Source.Signature) (key : String) :=
  sig.formals.findIdx? (·.name == key)

def resolve (p : Frame.Order.Program) (inv : Invocation) (sig : Source.Signature) (first last : Nat)
    (result : CallResult) : Result Delivery := do
  let some pos := position sig result.formal | throw s!"missing result formal '{result.formal}'"
  let some slot := inv.args[pos]? | throw s!"missing result actual {pos}"
  let .reg saved ← Capture.operand p.script result.held | throw "unnamed result storage"
  let .reg target ← Capture.operand p.script result.destination | throw "unnamed result target"
  let mid := copyAt p first last slot saved
  let send := if saved = target then last else copyAt p mid last saved target
  return ⟨pos,slot,saved,target,mid,send⟩

def Bound (d : Delivery) (s : Frame.Script) (i : Invocation) (sig : Source.Signature) (r : CallResult) :=
  (sig.formals[d.pos]?).map Source.Formal.name = some r.formal ∧ i.args[d.pos]? = some d.slot ∧
    Capture.operand s r.held = .ok (.reg d.saved) ∧ Capture.operand s r.destination = .ok (.reg d.target)

theorem resolve_bound (hit : resolve p inv sig first last r = .ok d) : d.Bound p.script inv sig r := by
  unfold resolve at hit
  split at hit
  · rename_i pos index
    split at hit
    · rename_i source actual
      obtain ⟨saved,h,rest⟩ := Result.bind_ok hit
      cases saved with
      | lit w => contradiction
      | reg _ =>
        obtain ⟨dst,target,eq⟩ := Result.bind_ok rest
        cases dst with
        | lit w => contradiction
        | reg k =>
          cases eq
          refine ⟨?_,actual,h,target⟩
          obtain ⟨bound,key,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
          simpa [List.getElem?_eq_getElem bound] using key
    · contradiction
  · contradiction

def location (d : Delivery) (i : Nat) :=
  if i ≤ d.captureAt then d.slot else if i ≤ d.sendAt then d.saved else d.target

abbrev Valid (d : Delivery) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (first last : Nat) :=
  d.slot < q.decl.slots.length ∧ d.slot ∉ inv.args.drop (d.pos+1) ∧ d.location first = d.slot ∧
    d.location last = d.target ∧ Frame.Order.Holds p q first last (fun i => .current (d.location i))

theorem Valid.received {d : Delivery} (v : d.Valid p q inv first last)
    (position : inv.args[d.pos]? = some d.slot) (width : (slots : Slots).size = q.decl.slots.length) (reply : Slots) :
    (restoreArgs (moveArgs slots inv.args) inv.args reply)[d.slot]? = some reply[d.pos]! := by
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp position
  have parts : inv.args.take d.pos ++ d.slot :: inv.args.drop (d.pos+1) = inv.args := by
    rw [←hit,←List.drop_eq_getElem_cons bound,List.take_append_drop]
  have ok := Range.restore_last_actual (moveArgs slots inv.args) reply (inv.args.take d.pos) (inv.args.drop (d.pos+1))
    d.slot (by rw [moveArgs_size,width]; exact v.1) v.2.1
  simpa [parts,List.length_take,Nat.min_eq_left (Nat.le_of_lt bound)] using ok

theorem Valid.delivered {d : Delivery} (v : d.Valid p q inv first last)
    (seen : Frame.Order.Arrived p q policy first last start last out) : liveAt out d.target = liveAt start d.slot := by
  have observed := seen.2.2 _ v.2.2.2.2.carried
  simpa [Frame.Order.Place.value,v.2.2.1,v.2.2.2.1] using observed

end Delivery
def Dropped.binding (r : Dropped) : CallResult := ⟨r.formal,r.place,r.place⟩

namespace Delivery

private def disposal (p : Frame.Order.Program) (first last slot : Nat) :=
  ((List.range' first (last-first)).find? fun i => match p.read i with
    | some (.step (.drop j) ..) => j == slot
    | _ => false).getD last

private def released (slot at_ i : Nat) : Frame.Order.Place :=
  if i ≤ at_ then .vacancy slot else .current slot

abbrev Disposed (d : Delivery) (p : Frame.Order.Program) (q : CheckedProc) (first last : Nat) :=
  let at_ := disposal p first last d.slot
  d.target = d.slot ∧ d.slot < q.decl.slots.length ∧ first ≤ at_ ∧ at_ < last ∧
    Frame.Order.Holds p q first last (released d.slot at_)

theorem Disposed.vacant {d : Delivery} (v : d.Disposed p q first last)
    (seen : Frame.Order.Arrived p q policy first last start last out) (width : out.size = q.decl.slots.length) :
    out[d.slot]? = some none := by
  have same := seen.2.2 _ v.2.2.2.2.carried
  simp only [released,if_pos v.2.2.1,if_neg (Nat.not_le.mpr v.2.2.2.1),Frame.Order.Place.value] at same
  have inside : d.slot < out.size := width ▸ v.2.1
  rw [Array.getElem?_eq_getElem inside]
  cases val : out[d.slot] with
  | none => rfl
  | some x => simp [liveAt,inside,val] at same

end Delivery
end Vive.Compiler.Correspondence.Framed
