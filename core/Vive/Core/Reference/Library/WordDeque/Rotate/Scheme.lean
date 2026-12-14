-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Slots

/-! A full ring retains its physical slots. A long sparse turn returns
    through the interval worker. A short one advances a single
    position at a time, independently of unused registers. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

variable {q d : Operation}
private def validAt (q : Operation) (k : Phase) :=
  ∀ x : Input α q k, ∀ slots, (scheme (α:=α) q).invariant.progress ⟨_,x⟩ k.units ((dest q k).destination true (env q k x) slots)

private theorem notMoving (h : s = .invalid ∨ s = .skip) : validAt (α:=α) q (.start s) := by
  intro x slots
  have route_ : route q x.val = s := x.property
  have enabled_ := enters route_
  rcases h with rfl | rfl
  all_goals
    refine ⟨?_,by change 1 ≤ 13;decide⟩
    change goal q _ x = _
    simp [goal,enabled_,Operation.result,route_]; rfl

private theorem dense : validAt (α:=α) q (.start .full) := by
  intro x _
  have route_ : route q x.val = .full := x.property
  obtain ⟨ok,_,eq⟩ := holds route_
  refine ⟨?_,by change 1 ≤ 13;decide⟩
  change Flow.End.mk (decide (enabled x.val)) (params q (q.result x.val) x.val.a) x.val.mem = _
  have storage := q.full x.val eq
  unfold params Ring.owner
  rw [decide_eq_true ok,storage,Operation.result,route_]
  rfl

private theorem prepare : validAt (α:=α) q (.start (.sparse d false)) := by
  intro x slots
  have t : route q x.val = .sparse d false := x.property
  let run := Run.enter q d x.val t slots
  refine ⟨⟨_,node q d run⟩,rfl,?_,?_,?_⟩
  · change Flow.End.mk true (params q (turn d x.val.deq (amount q x.val d)) x.val.a) x.val.mem =
      Flow.End.mk (decide (enabled x.val)) (params q (q.result x.val) x.val.a) x.val.mem
    rw [decide_eq_true (holds t).1,Operation.result,t]
  · rw [present]
    change _ = (Flow.Site.mk (phasePc d) (mid q d false (.ref .head) (selected q d)) 0).eval
      ((env q (.start (.sparse d false)) x).withSaved slots)
    rw [render,selected_val]; rfl
  · change 1+(amount q x.val d+1) ≤ 13
    have h := of_decide_eq_false (large t)
    rw [chosen t] at h;omega

private theorem bulk : validAt (α:=α) q (.start (.sparse d true)) := by
  intro x _
  refine ⟨?_,by change 6 ≤ 13;decide⟩
  change goal q _ x = _
  simp only [goal,decide_eq_true (holds x.property).1]; rfl

private theorem stop : validAt (α:=α) q (.loop d .stop) := by
  intro x slots
  have z := stopped _ x.property
  refine ⟨?_,by change 1 ≤ x.val.k+1; omega⟩
  change Flow.End.mk true (params q (x.val.final d) x.val.r.a) x.val.r.mem = _
  rw [Run.final,z,zero _ x.val.r.valid]; rfl

private theorem nextPosition (x : Input α q (.loop d (.step b))) :
    (one d x.val.r.deq).head.toUInt64 = (env q (.loop d (.step b)) x).number (changedHead d b) := by
  let r := x.val.r
  have nz : 0 < r.deq.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) x.val.spare
  obtain ⟨_,edge⟩ := active _ x.property
  cases d
  · change (r.deq.pos 1).toUInt64 = _
    have eq : decide (r.deq.head+1=r.deq.cap) = b := edge
    rw [r.valid.next_head nz]
    cases b
    · rw [if_neg (of_decide_eq_false eq)]; rfl
    · rw [if_pos (of_decide_eq_true eq)]; rfl
  · rfl

private theorem progress : validAt (α:=α) q (.loop d (.step b)) := by
  intro x slots
  have nz := (active _ x.property).1
  let next := x.val.step d nz slots
  refine ⟨⟨_,node q d next⟩,rfl,?_,?_,?_⟩
  · exact congrArg (fun v => Flow.End.mk true (params q v x.val.r.a) x.val.r.mem) (x.val.remains nz d slots)
  · rw [present]
    change view q d (x.val.step d nz slots).r (one d x.val.r.deq).image.storage
      (one d x.val.r.deq).head.toUInt64 (x.val.k-1).toUInt64 slots =
      (Flow.Site.mk (phasePc d) (mid q d true (changedHead d b) .dec) 0).eval
        ((env q (.loop d (.step b)) x).withSaved slots)
    rw [same_view,render,←nextPosition]; rfl
  · change 1+(x.val.k-1+1) ≤ x.val.k+1; omega

theorem sound (q : Operation) : (scheme (α:=α) q).soundFor true := by
  intro k
  cases k with
  | start r =>
    cases r
    · exact notMoving (.inl rfl)
    · exact notMoving (.inr rfl)
    · exact dense
    · rename_i d b
      cases b
      · exact prepare
      · exact bulk
  | loop d e => cases e <;> first | exact stop | exact progress

end Rotate

end Vive.Core.Reference.Library.WordDeque
