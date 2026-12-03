-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Reserve
import Vive.Core.Reference.Library.Collection.Laws.Construction.Model

/-! The two selected reserve operations refine their staged
    natural-number requests, including a partial capacity increase
    after the second request is denied. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Reserve
open Code (links rows)
variable (r : Request)

@[simp] theorem requested : index r.input width=r.n.toNat := rfl
@[simp] theorem actual : index r.input cap=r.arena.cap := UInt64.toNat_ofNat_of_lt' r.bound
@[simp] theorem before : interpret r.input input=frame r r.arena := rfl
@[simp] theorem paid (d : Source) (n : Scalar) (b : Bool) (r : Input) (m : Memory) :
    (Demand.grow d n).paid r m b=(Reference.request r.policy m (index r n-d.cap r)).2 := by
  cases b <;> rfl
@[simp] theorem ask (d : Source) (n : Scalar) (r : Input) (m : Memory) :
    (Demand.grow d n).ask r m=Reference.request r.policy m (index r n-d.cap r) := rfl
@[simp] theorem wc : links.cap r.input=r.arena.links.size := rfl
@[simp] theorem rc : rows.cap r.input=r.arena.cap := rfl
@[simp] theorem policy : r.input.policy=r.policy := rfl
@[simp] theorem mem : r.input.mem=r.mem := rfl
theorem words (m : Scalar) (past) :
    value r.input (Issue.mark past (.grow links m)) =
      Value.owner r.arena.id (IndexedBuffer.extend r.arena.links (index r.input m) 0) := by
  let old := r.arena.links
  let n := index r.input m
  change (if n≤old.size then Value.owner _ old else Value.owner _ (IndexedBuffer.extend old n 0))=Value.owner _ (IndexedBuffer.extend old n 0)
  split <;> first | rfl | rename_i q; rw [already q]; rfl
theorem cells (m : Scalar) (past) :
    value r.input (Issue.mark past (.grow rows m)) =
      Value.indexed r.arena.count (IndexedBuffer.extend r.arena.rows (index r.input m) none) := by
  let old := r.arena.rows
  let n := index r.input m
  change (if n≤old.size then Value.indexed _ old else Value.indexed _ (IndexedBuffer.extend old n none))=Value.indexed _ (IndexedBuffer.extend old n none)
  split <;> first | rfl | rename_i q; rw [already q]; rfl
private theorem frame_ {o d : Term} (data : value r.input o=Value.indexed r.arena.count (IndexedBuffer.extend r.arena.rows k none))
    (links_ : value r.input d=Value.owner r.arena.id (IndexedBuffer.extend r.arena.links q 0)) :
    interpret r.input (fields o d)=frame r (r.arena.grow q k) := by
  unfold frame Arena.pack
  rw [Arena.grow_count]
  have packed : value r.input (Code.arena o d)=Value.record [value r.input o,value r.input d,
    .word r.arena.front,.word r.arena.back,.word r.arena.top,.word r.arena.vacant] := rfl
  simp [fields,interpret,fill,packed,data,links_,Arena.grow]; rfl
def exec (r : Request) (t : Tree Outcome) := (Contract.mk input t).spec r.input
theorem math (v : Scalar) (h : index r.input v ≤ limit) : exec r (extend v)=packet r (pay r (index r.input v)) := by
  have eq : index r.input (v+v)=index r.input v * 2 := by rw [Laws.add _ (by unfold limit at h; omega)]; omega
  have data : value r.input (store rows)=Value.indexed r.arena.count (IndexedBuffer.extend r.arena.rows 0 none) := by simp; rfl
  have word_ := words r (v+v) []
  rw [eq] at word_
  have pass := frame_ r (cells r v [.request (.grow links (v+v)) true]) word_
  have fail := frame_ r data word_
  simp only [exec,extend,Contract.spec,Contract.answer,Adapter.Diagram.eval,Question.test,Action.apply,List.foldl_cons,
    List.foldl_nil,List.cons_append,List.nil_append,ask,paid,eq,before,rc,wc,mem,policy,pay,success]
  split <;> simp_all [packet,Action.apply]
  split <;> simp_all [Action.apply]

@[simp] theorem conditional (q) (l k : Tree Outcome) :
    exec r (.branch q l k)=if q.test r.input then exec r l else exec r k := Construction.conditional ..
theorem biggest_eq (h : index r.input a≤limit) (g : r.n.toNat≤limit) :
    exec r (biggest a)=packet r (pay r (max (index r.input a) r.n.toNat)) := by
  simp only [biggest,conditional,Laws.lt,requested,decide_eq_true_eq]
  split
  · rename_i p; rw [Nat.max_eq_right (Nat.le_of_lt p)]; exact math r width g
  · rename_i p; rw [Nat.max_eq_left (Nat.le_of_not_gt p)]; exact math r _ h
theorem grows (h : r.n.toNat≤limit) : exec r grow=packet r (pay r (target r)) := by
  have check : index r.input cap≤index r.input half ↔ r.arena.cap+r.arena.cap≤limit := by
    rw [actual]; change _ ≤ 4611686018427387903 ↔ _; unfold limit; omega
  simp only [grow,target,conditional,Laws.le,decide_eq_true_eq,check]
  split
  · rename_i fit
    have d : index r.input (cap+cap)=r.arena.cap+r.arena.cap := by
      rw [Laws.add _ (by rw [actual]; unfold limit at fit; omega),actual]
    have four : index r.input 4=4 := rfl
    simp only [Laws.lt,four,d,decide_eq_true_eq]
    split
    · rename_i q
      rw [Nat.max_eq_right (Nat.le_of_lt q)]
      exact biggest_eq r (a:=4) (show 4≤limit by decide) h
    · rename_i q
      rw [Nat.max_eq_left (Nat.le_of_not_gt q),biggest_eq r (by rw [d]; exact fit) h,d]
  · exact math r width h

theorem exact : reserve.spec r.input=spec r := by
  have b : index r.input maximum=limit := rfl
  change exec r (.branch (.cmp .lt cap width) (.branch (.cmp .le width maximum) grow early) retain)=_
  simp only [conditional,Laws.le,Laws.lt,requested,actual,b,decide_eq_true_eq,spec,after]
  by_cases enough : r.n.toNat≤r.arena.cap
  · rw [if_neg (Nat.not_lt_of_ge enough),if_pos enough]; rfl
  · rw [if_pos (Nat.lt_of_not_ge enough),if_neg enough]
    by_cases size : r.n.toNat≤limit
    · rw [if_pos size,if_pos size]; exact grows r size
    · rw [if_neg size,if_neg size]; rfl
end Reserve
end Linked

end Vive.Core.Reference.Library.Collection
