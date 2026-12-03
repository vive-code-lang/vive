-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Chunks.Advance

/-! The selected model returns the exact chunk and its successor
    state, borrowing the same source array. Exhaustion retains
    the old cursor and leaves the result absent. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
open Laws
open Sequence (view)
open Adapter (Diagram)
variable {r : Input} {back exact_ : Bool}

def frame_ (r : Input) (t : Geometry.Bounds) (v : Option Value) := #[some (view.encode r),some (encode t),v]
def args_ (r : Input) := frame_ r (bounds r) none
def item (r : Input) (back exact_ : Bool) :=
  let first := offset r back exact_
  descriptor view r first (first+width_ r back exact_)
def produced (r : Input) (back exact_ : Bool) :=
  frame_ r (post r back exact_) (some (item r back exact_))
def result (r : Input) (back exact_ : Bool) : Adapter.Call :=
  ⟨args_ r,r.mem,r.policy,0,decide (live r),if live r then produced r back exact_ else args_ r,r.mem⟩
@[simp] theorem initialFields (r : Input) : interpret r input=args_ r := by
  simp [args_,input,interpret,frame_,indexed,bounds]

private theorem offer (h : valid r exact_) (nz : live r) (i : Scalar) (e : index r i=width_ r back exact_) :
    let t := eval r (publish (forward r back) back exact_ i)
    t.ok=true ∧ interpret r t.fields=produced r back exact_ ∧ t.trace=[] := by
  have off := origin h nz i e
  have end_ := (h.cover (back:=back) nz).2.1
  have ok : offset r back exact_+width_ r back exact_≤(view.view r).size := Nat.le_trans end_ h.bound
  have updated := update_eq h nz i e
  simp only [eval,publish,Diagram.eval,Laws.range,off,e,ok,decide_true,↓reduceIte,lastEq nz]
  by_cases one : (bounds r).count=1 <;> simp [one] at updated <;>
    simp [Diagram.eval,one,success,fill,interpret,produced,frame_,indexed,updated,off,e,item]

theorem next_exact (h : valid r exact_) : (next back exact_).spec r=result r back exact_ := by
  by_cases nz : live r
  · have n : (bounds r).count≠0 := Nat.ne_of_gt nz
    have route : (next back exact_).answer r =
        eval r (publish (forward r back) back exact_ (chosen r back exact_)) := by
      simp only [Contract.answer,next,eval,chosen,Diagram.eval,Diagram.eval_bind,direction]
      simp only [Laws.eq,count,atZero,
        n,decide_false,Bool.false_eq_true,↓reduceIte]
      cases forward r back <;> rfl
    obtain ⟨accepted,fields,trace⟩ := offer h nz (chosen r back exact_) (pick_eq h nz)
    unfold result Contract.spec; rw [route]
    simp only [accepted,fields,trace,List.foldl_nil,nz,decide_true,↓reduceIte]
    simp [next]
  · have n : (bounds r).count=0 := Nat.eq_zero_of_not_pos nz
    simp [next,Contract.spec,Contract.answer,result,Diagram.eval,refuse,n,nz]

def remStart (r : Input) := Geometry.restAt (view.len r) (bounds r)
def rest (r : Input) := descriptor view r (remStart r) (remStart r+(bounds r).short)
theorem remainder_exact (h : valid r true) (bounded : Laws.bounded view r) :
    remainder.spec r=observed r args 1 (some [rest r]) := by
  have sep := h.disjoint rfl
  have order := h.order
  have bound := h.bound
  have le : (bounds r).short ≤ view.len r := by unfold Geometry.excludes at sep; split at sep <;> omega
  have same := atLength r view bounded
  have eq : index r (Collection.length view-current.short) = view.len r-(bounds r).short := by
    rw [Laws.sub r (by rw [pending,same]; exact le),same,pending]
  have len : (view.view r).size=view.len r := rfl
  unfold remainder
  rw [read]
  by_cases rev : (bounds r).reverse=0 <;>
    simp [Diagram.eval,rev,Sequence.openAt,eq,len,le,yes,rest,remStart,Geometry.restAt,Nat.sub_add_cancel le]
end Chunks

end Vive.Core.Reference.Library.Collection
