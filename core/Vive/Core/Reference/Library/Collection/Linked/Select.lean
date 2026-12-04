-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Place
import Vive.Core.Reference.Library.Collection.Linked.ReserveProof
import Vive.Core.Reference.Library.Collection.Linked.Frame

/-! The source either follows the first free link or uses the next
    unissued handle. Only a full arena without spare handles
    enters its growth plan. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Select
open Stages
open Adapter (Diagram)
def next := Code.top+1
structure Choice extends Reserve.Stage where
  node : Scalar
  high : Scalar
  spare : Scalar
def fresh (s : Reserve.Stage) := Choice.mk s next next 0
def reused (p : Scalar) := Choice.mk (Reserve.stage true) Code.free Code.top p
def choose : Work Choice :=
  .branch (.cmp .eq Code.free 0)
    (.branch (.cmp .le Reserve.cap Code.top) ((Reserve.plan next).bind fun s => ready (fresh s))
      (ready (fresh (Reserve.stage true))))
    (Stages.step (Code.neighbor Code.free false) (ready ∘ reused))

def approves (r : Context) (o : Owned) (v : Choice) :=
  v.ok=o.available ∧ Frame r v.image o.prepared.arena ∧ Bundle.state r.input v.trace=o.prepared.mem ∧
    evaluate r.input v.node=o.prepared.handle ∧ evaluate r.input v.high=o.prepared.high ∧
    evaluate r.input v.spare=o.prepared.spare

variable {x : Context} {r : Owned}
def agrees (x : Context) (r : Owned) := x.toState=r.toState
theorem bound (h : agrees x r) : Frame x Code.old r.arena := by rw [←h]; exact Frame.original _
theorem advance (h : agrees x r) : evaluate x.input next=r.next := by
  unfold next Owned.next; rw [Laws.evaluateAdd,show evaluate x.input Code.top=r.arena.top from (bound h).top]; rfl
@[simp] theorem pool (r : Owned) : r.prepared.free=r.free := rfl
@[simp] theorem items (r : Owned) : r.prepared.items=r.items := rfl
@[simp] theorem top_ (r : Owned) : r.prepared.arena.top=r.arena.top := Reserve.top _
@[simp] theorem forward (r : Owned) : r.prepared.next=r.next := by simp [Owned.next]
@[simp] theorem location (r : Owned) : r.prepared.handle=r.handle := by simp [Owned.handle]
@[simp] theorem high_ (r : Owned) : r.prepared.high=r.high := by simp [Owned.high]
@[simp] theorem tail_ (r : Owned) : r.prepared.spare=r.spare := rfl
theorem idle (h : agrees x r) (enough : r.enough) :
    Reserve.holds x (Reserve.stage true) (Reserve.after (r.request r.required)) := by
  obtain ⟨prep,ok⟩ := r.supplies enough
  change true=r.available ∧ Frame x Code.old r.prepared.arena ∧ x.mem=r.prepared.mem
  rw [prep,ok]; exact ⟨rfl,bound h,congrArg State.mem h⟩
theorem newborn (h : agrees x r) (nil_ : r.free=[]) (s : Reserve.Stage)
    (p : Reserve.holds x s (Reserve.after (r.request r.required))) : approves x r (fresh s) := by
  refine ⟨p.1,p.2.1,p.2.2,?_,?_,?_⟩
  · simp [fresh,advance h,Owned.handle,nil_]
  · simp [fresh,advance h,Owned.high,nil_]
  · simp [fresh,Owned.spare,Owned.remainder,nil_,initialFree]; rfl
private theorem selectNew (h : agrees x r) (off : r.free=[]) :
    Continues x.input (.branch (.cmp .le Reserve.cap Code.top)
      ((Reserve.plan next).bind fun s => ready (fresh s)) (ready (fresh (Reserve.stage true)))) (approves x r) := by
  have equals : Reserve.Origin x (r.request r.required) := h
  have width : index x.input Reserve.cap=r.arena.cap := Reserve.actual equals
  have top : index x.input Code.top=r.arena.top.toNat := congrArg UInt64.toNat (bound h).top
  have q : Question.test x.input (.cmp .le Reserve.cap Code.top) = decide (r.arena.cap≤r.arena.top.toNat) := by
    simp [width,top]
  by_cases room : r.arena.top.toNat<r.arena.cap
  · exact false_ (by rw [q]; simp [Nat.not_le_of_gt room]) (supplied (newborn h off _ (idle h (.inr room))))
  · apply true_ (by rw [q]; simp [Nat.le_of_not_gt room])
    have n : index x.input next=(r.request r.required).n.toNat := by
      simp [index,advance h,Owned.request,Owned.required,off]
    let s := (Reserve.plan next).eval (Question.test x.input)
    exact ⟨fresh s,by rw [Diagram.eval_bind]; rfl,newborn h off s (Reserve.stage_eq equals n)⟩
private theorem selectOld (h : agrees x r) (slot : r.free=k::ks) :
    Continues x.input (Stages.step (Code.neighbor Code.free false) (ready ∘ reused)) (approves x r) := by
  have at_ := r.managed.slots
  rw [slot] at at_
  have current : evaluate x.input Code.free=k := by
    change evaluate x.input Code.old.free=_
    rw [(bound h).free,r.managed.head,slot]; rfl
  have nx : x.arena.near k false=some (initialFree ks) := by rw [h]; exact at_.2.1
  have ready := idle h (.inl (by simp [slot]))
  apply (read current at_.1.valid nx).then_
  intro p e
  apply supplied
  refine ⟨ready.1,ready.2.1,ready.2.2,?_,?_,?_⟩
  · simp [reused,current,Owned.handle,slot]
  · simp [reused,Owned.high,slot]; exact (bound h).top
  · simpa [reused,Owned.spare,Owned.remainder,slot] using e
theorem selected (h : agrees x r) : Continues x.input choose (approves x r) := by
  have free : evaluate x.input Code.free=initialFree r.free := ((bound h).free).trans r.managed.head
  cases pool : r.free
  · exact true_ (by rw [Context.isZero,free,pool]; rfl) (selectNew h pool)
  · rename_i k ks
    have h' := r.managed.slots
    rw [pool] at h'
    have n : initialFree (k::ks)≠0 := h'.1.valid.1
    exact false_ (by rw [Context.isZero,free,pool]; exact decide_eq_false n) (selectOld h pool)
end Select
end Linked

end Vive.Core.Reference.Library.Collection
