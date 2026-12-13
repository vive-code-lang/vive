-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Request

/-! Range acquisition preserves the original deque when
    either endpoint is invalid. The run pair reports the
    lengths on each side of the physical wrap. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

def env (r : Request) (cells : Array (Option Value)) (lo hi ix : Nat) (v : Value) : Input where
  store k := match k.kind with | .sparse=>cells | f=>Store.blank f
  mem:=r.mem
  policy:=r.policy
  scalar
    | "low"=>lo.toUInt64 | "high"=>hi.toUInt64 | "index"=>ix.toUInt64 | _=>r.ring.head.toUInt64
  object _:=v
namespace Request
variable (r : Request)
def input := env r r.ring.cells r.lo r.hi r.at_ (.word 0)
local notation "e" => r.input
@[simp] theorem mem_ : (e).mem=r.mem := rfl
@[simp] theorem policy_ : (e).policy=r.policy := rfl
@[simp] theorem low_ : evaluate e Plan.low=r.lo.toUInt64 := rfl
@[simp] theorem high_ : evaluate e Plan.high=r.hi.toUInt64 := rfl
@[simp] theorem ix_ : evaluate e Plan.ix=r.at_.toUInt64 := rfl
@[simp] theorem low : Collection.index e Plan.low=r.lo := UInt64.toNat_ofNat_of_lt' r.first.toNat_lt
@[simp] theorem high : Collection.index e Plan.high=r.hi := UInt64.toNat_ofNat_of_lt' r.second.toNat_lt
@[simp] theorem ix : Collection.index e Plan.ix=r.at_ := UInt64.toNat_ofNat_of_lt' r.index.toNat_lt
@[simp] theorem head : Collection.index e Plan.head=r.ring.head := UInt64.toNat_ofNat_of_lt' r.valid.fits.2.1
@[simp] theorem cap : Collection.index e Plan.cap=r.ring.cap := UInt64.toNat_ofNat_of_lt' r.valid.fits.1
@[simp] theorem n : evaluate e Plan.len=r.len.toUInt64 := by
  change (Store.count r.ring.cells).toUInt64=_
  rw [r.valid.count]
@[simp] theorem length : Collection.index e Plan.len=r.len := by unfold Collection.index;rw [n];exact UInt64.toNat_ofNat_of_lt' r.valid.fits.2.2
theorem cells : value e Plan.row=r.ring.storage := by
  change Value.indexed (Store.count r.ring.cells) _=_;rw [r.valid.count];rfl
@[simp] theorem ring_ : value e Plan.ring=r.ring.value := by simp [Plan.ring,Plan.ring_,cells];rfl
theorem queue (a b) : value e (Plan.queue Plan.ring a b)=r.full (Collection.index e a) (Collection.index e b) := by
  simp [Plan.queue,Collection.index,full,wrap,role,ring_,val]
@[simp] theorem token_ : value e (Plan.queue Plan.ring Plan.low Plan.high)=r.token .iter := by rw [queue,low,high];rfl
private theorem selected (b : Bool) : (Plan.start b).spec e=r.start b := by
  simp only [Plan.start,start,range,Contract.spec,Contract.answer]
  cases b
  · simp [call,success,Adapter.Diagram.eval,interpret,Option.map,queue]
  · simp only [↓reduceIte,Adapter.Diagram.eval,Laws.le,low,high,length,decide_eq_true_eq]
    by_cases a : r.lo≤r.hi <;> by_cases z : r.hi≤r.len <;>
      simp [a,z,bounded,success,refuse,Adapter.Diagram.eval,interpret,Option.map,queue,call,lo,hi,token_,full,token] <;> rfl
private theorem capacity_ : Collection.index e Plan.capacity_=r.ring.cap-r.ring.head := by
  rw [Plan.capacity_,Laws.sub _ (by rw [cap,head];exact r.valid.head_le),cap,head]
private theorem split (before : Fields) (after_ : Scalar → Fields) :
    ∃ a, Collection.index e a = r.ring.first ∧ Collection.index e (Plan.len-a) = r.ring.second ∧
      (Plan.split before after_).answer e = ⟨true,after_ a,[]⟩ := by
  let a := if r.len<r.ring.cap-r.ring.head then Plan.len else Plan.capacity_
  have idx : Collection.index e a=r.ring.first := by
    unfold a Data.first;split
    · rename_i h; rw [length,Nat.min_eq_left (Nat.le_of_lt h)]
    · rename_i h; rw [capacity_,Nat.min_eq_right (Nat.le_of_not_gt h)]
  have width : Collection.index e (Plan.len-a)=r.ring.second := by
    rw [Laws.sub _ (by rw [idx,length];exact Nat.min_le_left ..),idx,length];rfl
  refine ⟨a,idx,width,?_⟩
  simp only [Plan.split,Contract.answer,Adapter.Diagram.eval,Laws.lt,length,capacity_,decide_eq_true_eq,a]
  split <;> rfl
private theorem runs : Plan.runs.spec e=r.pair := by
  obtain ⟨a,idx,width,c⟩ := r.split [Plan.ring,none] fun a => [none,Plan.queue Plan.ring a (Plan.len-a)]
  unfold Plan.runs
  rw [Contract.spec,c]
  simp only [Plan.split,interpret,List.map_cons,Option.map,queue,idx,width,ring_];rfl
private theorem shared_ : Plan.shared.spec e=r.shared := by
  have root : value e Plan.ring.ref=Value.reference r.ring.value := congrArg Value.reference r.ring_
  have run (i n) : value e (Plan.piece i n)=piece (Collection.index e i) (Collection.index e n) := by
    simp [Plan.piece,piece,Collection.index,val]
  obtain ⟨a,idx,width,c⟩ := r.split [Plan.ring.ref,none,none] fun a =>
    [Plan.ring.ref,Plan.piece Plan.head a,Plan.piece 0 (Plan.len-a)]
  unfold Plan.shared
  rw [Contract.spec,c]
  simp only [Plan.split,interpret,List.map_cons,Option.map,root,run,head,idx,width];rfl
private theorem closed : Plan.close.spec e=r.close := by
  simp only [Plan.close,Contract.spec,Contract.answer,success,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,token_,ring_];rfl
private theorem measured (b : Bool) : (Plan.size b).spec e=r.size b := by
  have a : value e (Plan.queue Plan.ring Plan.low Plan.high).ref=Value.reference (r.token .iter) := congrArg Value.reference r.token_
  have h : evaluate e (Plan.high-Plan.low)=r.second-r.first := by
    change r.second.toNat.toUInt64-r.first.toNat.toUInt64=_;simp
  cases b <;> simp [Plan.size,readOnly,Adapter.Diagram.bind,Contract.spec,Contract.answer,yes,fill,Adapter.Diagram.eval,interpret,Option.map,
    a,h,size,call,lo,hi] <;> rfl
end Request
def open? (b) := Delegate.lift (opened b) Request.input (fun r=>r.selected b)
def runs? := Delegate.lift Request.pair Request.input Request.runs
def shared? := Delegate.lift Request.shared Request.input Request.shared_
def size? (b) := Delegate.lift (Ring.size b) Request.input (fun r=>r.measured b)
def close? := Delegate.lift Request.close Request.input Request.closed
end Ring

end Vive.Core.Reference.Library.Collection
