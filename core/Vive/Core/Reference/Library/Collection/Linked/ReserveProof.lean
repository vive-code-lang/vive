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
open Adapter (Diagram)
variable {r : Request} {x : Context}
def Origin (x : Context) (r : Request) := x.toState=r.toState
def holds (x : Context) (d : Stage) (expected : Outcome_) :=
  d.ok=expected.ok ∧ Frame x d.image expected.state.arena ∧ Bundle.state x.input d.trace=expected.state.mem
def check (x : Context) (t : Tree Stage) := holds x (t.eval (Question.test x.input))
theorem actual (e : Origin x r) : index x.input cap=r.arena.cap := by
  change x.arena.cap.toUInt64.toNat=r.arena.cap
  rw [e]; exact UInt64.toNat_ofNat_of_lt' r.bound
@[simp] theorem paid (d : Source) (n : Scalar) (b : Bool) (r : Input) (m : Memory) :
    (Demand.grow d n).paid r m b=(Reference.request r.policy m (index r n-d.cap r)).2 := by cases b <;> rfl
@[simp] theorem ask (d : Source) (n : Scalar) (r : Input) (m : Memory) :
    (Demand.grow d n).ask r m=Reference.request r.policy m (index r n-d.cap r) := rfl
theorem words (x : Context) (m : Scalar) (past) :
    value x.input (Issue.mark past (.grow links m)) =
      Value.owner x.arena.id (IndexedBuffer.extend x.arena.links (index x.input m) 0) := by
  let old := x.arena.links
  let n := index x.input m
  change (if n≤old.size then Value.owner _ old else Value.owner _ (IndexedBuffer.extend old n 0))=Value.owner _ (IndexedBuffer.extend old n 0)
  split <;> first | rfl | rename_i q; rw [already q]; rfl
theorem cells (x : Context) (m : Scalar) (past) :
    value x.input (Issue.mark past (.grow rows m)) =
      Value.indexed x.arena.count (IndexedBuffer.extend x.arena.rows (index x.input m) none) := by
  let old := x.arena.rows
  let n := index x.input m
  change (if n≤old.size then Value.indexed _ old else Value.indexed _ (IndexedBuffer.extend old n none))=Value.indexed _ (IndexedBuffer.extend old n none)
  split <;> first | rfl | rename_i q; rw [already q]; rfl
private theorem frame_ (data : value x.input t=Value.indexed x.arena.count (IndexedBuffer.extend x.arena.rows k none))
    (links_ : value x.input v=Value.owner x.arena.id (IndexedBuffer.extend x.arena.links q 0)) :
    Frame x {Code.old with data:=t,ptr:=v} (x.arena.grow q k) := by
  refine ⟨?_,links_,rfl,rfl,rfl,rfl⟩
  unfold backing; rw [Arena.grow_count]; exact data
theorem math (e : Origin x r) (v : Scalar) (h : index x.input v ≤ limit) : check x (extend v) (pay r (index x.input v)) := by
  have eq : index x.input (v+v)=index x.input v * 2 := by rw [Laws.add _ (by unfold limit at h; omega)]; omega
  have data : value x.input Code.old.data=Value.indexed x.arena.count (IndexedBuffer.extend x.arena.rows 0 none) := by simp; rfl
  have word_ := words x (v+v) []
  rw [eq] at word_
  have pass := frame_ (cells x v [.request (.grow links (v+v)) true]) word_
  have fail := frame_ data word_
  have old := Frame.original x
  have w : links.cap x.input=x.arena.links.size := rfl
  have c : rows.cap x.input=x.arena.cap := rfl
  have mem : x.input.mem=x.mem := rfl
  have p : x.input.policy=x.policy := rfl
  unfold Origin at e
  simp only [check,extend,Diagram.eval,Question.test,Action.apply,List.foldl_cons,
    List.foldl_nil,List.cons_append,List.nil_append,ask,paid,eq,w,c,mem,p,pay,←e]
  split <;> (try split) <;> simp_all [holds,Bundle.state,Action.apply]
theorem unchanged (e : Origin x r) (v : Bool) : holds x (stage v) (keep r v) := by
  unfold holds stage keep; dsimp only
  rw [←e]; exact ⟨rfl,Frame.original _,rfl⟩
variable {q : Scalar}
theorem biggest_eq (e : Origin x r) (n : index x.input q=r.n.toNat) (h : index x.input a≤limit) (g : r.n.toNat≤limit) :
    check x (biggest q a) (pay r (max (index x.input a) r.n.toNat)) := by
  simp only [biggest,check,Diagram.eval,Laws.lt,n,decide_eq_true_eq]
  split
  · rename_i p; rw [Nat.max_eq_right (Nat.le_of_lt p),←n]; exact math e q (by omega)
  · rename_i p; rw [Nat.max_eq_left (Nat.le_of_not_gt p)]; exact math e _ h
theorem grows (e : Origin x r) (n : index x.input q=r.n.toNat) (h : r.n.toNat≤limit) : check x (grow q) (pay r (target r)) := by
  have testing : index x.input cap≤index x.input half ↔ r.arena.cap+r.arena.cap≤limit := by
    rw [actual e]; change _ ≤ 4611686018427387903 ↔ _; unfold limit; omega
  simp only [check,grow,target,Diagram.eval,Laws.le,decide_eq_true_eq,testing]
  split
  · rename_i fit
    have d : index x.input (cap+cap)=r.arena.cap+r.arena.cap := by
      rw [Laws.add _ (by rw [actual e]; unfold limit at fit; omega),actual e]
    have four : index x.input 4=4 := rfl
    simp only [Laws.lt,four,d,decide_eq_true_eq]
    split
    · rename_i w
      rw [Nat.max_eq_right (Nat.le_of_lt w)]
      exact biggest_eq e n (a:=4) (show 4≤limit by decide) h
    · rename_i w
      rw [Nat.max_eq_left (Nat.le_of_not_gt w),←d]
      exact biggest_eq e n (by rw [d]; exact fit) h
  · rw [←n]; exact math e q (by omega)
theorem stage_eq (e : Origin x r) (n : index x.input q=r.n.toNat) : check x (plan q) (after r) := by
  have b : index x.input maximum=limit := rfl
  simp only [check,plan,Diagram.eval,Laws.le,Laws.lt,n,actual e,b,decide_eq_true_eq,after]
  by_cases enough : r.n.toNat≤r.arena.cap
  · rw [if_neg (Nat.not_lt_of_ge enough),if_pos enough]; exact unchanged e _
  · rw [if_pos (Nat.lt_of_not_ge enough),if_neg enough]
    by_cases size : r.n.toNat≤limit
    · rw [if_pos size,if_pos size]; exact grows e n size
    · rw [if_neg size,if_neg size]; exact unchanged e _
theorem exact (r : Request) : reserve.spec r.input=spec r := by
  let x := r.context
  let s := (plan width).eval (Question.test x.input)
  obtain ⟨ok,fields,mem⟩ := stage_eq (x:=x) (r:=r) (q:=width) rfl rfl
  have values : interpret x.input (fill [s.image.pack,bits width])=frame r (after r).state.arena := by
    simp [interpret,fill,show value x.input s.image.pack=_ from fields.pack]; rfl
  simp only [reserve,Contract.spec,Contract.answer,Diagram.eval_bind,Diagram.eval,finish]
  change Adapter.Call.mk _ _ _ _ s.ok (interpret x.input (fill [s.image.pack,bits width])) (Bundle.state x.input s.trace)=_
  rw [show s.ok=_ from ok,values,show Bundle.state x.input s.trace=_ from mem]; rfl
end Reserve
end Linked

end Vive.Core.Reference.Library.Collection
