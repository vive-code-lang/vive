-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.VisitBinding

/-! The mathematical visit packets agree with all three forms of
    yielding and restoring a node, including the owned iterator
    whose two directions share the updated token. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Visit
open Adapter (Diagram)
theorem start_eq (r : Full) : Code.start.spec r.input=create r := rfl
theorem close_eq (r : Window) : Code.out.spec r.input=close r := rfl
theorem length_eq (r : Window) : Code.left_.spec r.input=left r := by
  unfold left; rw [←r.valid.size]; simp; rfl

private theorem opening (r : Context) {n : Node} (h : Resident r.arena n) (p : evaluate r.input pos = n.id)
    (from_ : Term) (make : Term → Term) (bad : Tree Outcome) :
    (Contract.mk [some from_,none,none] (Code.taking pos make bad)).spec r.input=
      pull r.toState (value r.input from_) (some n)
        (fun _ => value r.input (make (Code.cursor (Code.changed (Code.takeSlot pos)) pos))) := by
  simp only [Code.taking,Contract.spec,Contract.answer,Diagram.eval,r.accepts h p,↓reduceIte,success]
  simp [interpret,pull,State.call,r.yields h p]; exact ⟨rfl,rfl,rfl⟩

private theorem handle (r : Context) (o : Option Node) (h : reached r.arena r.node o) (s : Bool) :
    (Code.inspect s).spec r.input=pull r.toState (value r.input (Code.scan s)) o (visit r.arena) := by
  unfold Code.inspect
  rw [Construction.conditional,Context.isZero,Context.focus]
  cases o
  · change r.node=0 at h; simp [h,pull]; rfl
  · rename_i n
    obtain ⟨eq,nz,item⟩ := h
    have live : Resident r.arena n := by unfold Resident; rw [←eq]; exact item
    have pos : evaluate r.input Code.current=n.id := eq
    simp only [nz.1,decide_false,Bool.false_eq_true,↓reduceIte]
    rw [opening r live pos]
    simp [pull,r.wrap_ live pos]
theorem inspect_eq (scan : Bool) (r : Cursor.Point) : (Code.inspect scan).spec r.input=inspect scan r := by
  let u := (Cursor.Move.mk r 0).context
  have h := handle u _ (Focus.member r.focus r.represented) scan
  cases scan <;> exact h
private theorem give (r : Return) (i) (src out : Term) :
    (Code.fill_ src out).spec (r.context i).input=r.call (value (r.context i).input src) (value (r.context i).input out) := by
  simp only [Code.fill_,Contract.spec,Contract.answer,Diagram.eval,r.accepts,↓reduceIte,success]; rfl
theorem cursor_eq (r : Return) : Code.closeVisit.spec r.input=cursor r := by
  rw [Code.closeVisit,Return.input,give,Context.cursor,r.restored]
  rfl
theorem put_eq (r : Settling) : Code.put.spec r.input=put r := by
  rw [Code.put,Settling.input,give,Context.owned,r.toReturn.restored]; rfl
private theorem one (b : Bool) (x : Context) (o : Option Node) (h : observations x.arena x.iter b o) :
    (Code.transfer b).spec x.input=pull x.toState (owner x.arena.pack x.iter) o (fun n => caught x.arena n (Iter.shift x.arena x.iter b)) := by
  unfold Code.transfer
  rw [Construction.conditional,Context.isZero,Context.ix]
  cases o
  · change x.iter.left=0 at h
    simp [h,pull]; rfl
  · rename_i n
    obtain ⟨len,v,eq,cell,near⟩ := h
    have live : Resident x.arena n := cell
    have pos : evaluate x.input (Code.slot b)=n.id := by rw [Context.slot_,eq]
    have usable : valid (evaluate x.input (Code.slot b)) := by rw [pos]; exact v
    simp only [len,decide_false,Bool.false_eq_true,↓reduceIte,Construction.conditional,Context.bounded x usable,pos,near]
    rw [opening x live pos]
    simp only [pull,Context.wrap,x.wrap_ live pos,Context.holder,caught,Context.near x usable,Context.slot_,Iter.shift,len,↓reduceIte]
theorem take_eq (b : Bool) (r : Window) : (Code.transfer b).spec r.input=take b r :=
  one b _ _ (moves r.valid b).1

structure Keep extends Return where
  valid : Linked.valid node.id
  linked : (arena.near node.id false).isSome
def Keep.input (r : Keep) := r.toReturn.input
def keep (r : Keep) := extract r.toReturn
theorem keep_eq (r : Keep) : Code.keepVisit.spec r.input=keep r := by
  let u := r.context ⟨0,0,0⟩
  have pos : valid (evaluate u.input Code.current) := r.valid
  have ok : Question.test u.input (.fits Code.links (Code.address Code.current false) 1) := by rw [Context.bounded _ pos]; exact r.linked
  change Code.keepVisit.spec u.input=_
  rw [Code.keepVisit,Construction.conditional,if_pos ok]
  let out := tuple [Code.cursor Code.target (Code.near Code.current false)]
  change (Code.fill_ Code.cur out).spec u.input=_
  rw [show u=r.context ⟨0,0,0⟩ by rfl,give]
  have new : value u.input out=Value.record [point r.after ((r.arena.near r.node.id false).getD 0)] := by
    change Value.record [value u.input (Code.cursor Code.target (Code.near Code.current false))]=_
    rw [Context.cursor,Context.near _ pos,show value u.input Code.target=r.after.pack from r.toReturn.restored _]; rfl
  change r.call _ (value u.input out)=_
  rw [new]; rfl
end Visit
end Linked

end Vive.Core.Reference.Library.Collection
