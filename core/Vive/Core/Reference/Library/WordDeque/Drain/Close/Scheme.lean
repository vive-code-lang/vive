-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Slots

/-! The finish paths preserve the drain on refusal and return the
    same ordered survivors on every successful route. Each
    backedge pays for one move on the shorter side. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

private def validAt (k : Phase) :=
  ∀ x : Input α k, ∀ slots, (scheme (α:=α)).invariant.progress ⟨_,x⟩ 0 ((target k).destination true (env k x) slots)

private theorem busy : validAt (α:=α) (.start .busy) := by
  intro x _
  have live : x.val.d.active := holds x.property
  refine ⟨?_,by change 1 ≤ x.val.d.cost+1; omega⟩
  change goal _ x = _; simp [goal,result,live]; rfl

private theorem same : validAt (α:=α) (.start .same) := by
  intro x _
  obtain ⟨done,zero⟩ := holds x.property
  refine ⟨?_,by change 1 ≤ x.val.d.cost+1; omega⟩
  change goal _ x = _
  simp only [goal,result,if_neg done,decide_eq_true done,Cursor.finish,if_pos zero]
  rw [out,Ring.owner,←x.val.valid.no_width zero]; rfl

private theorem direct : validAt (α:=α) (.start (.travel s false)) := by
  intro x _
  have h := going x
  refine ⟨?_,by change 1 ≤ x.val.d.cost+1; omega⟩
  change goal _ x = _
  simp only [goal,result,if_neg h.empty,decide_eq_true h.empty,h.finish]
  rw [out,Ring.owner,←ready x.val h.empty s h.no]; cases s <;> rfl

private theorem enter : validAt (α:=α) (.start (.travel s true)) := by
  intro x slots
  have h := going x
  let t := first x.val s h.width h.yes slots
  refine ⟨⟨_,node t⟩,rfl,?_,?_,?_⟩
  · change _ = goal _ x
    simp only [goal,result,if_neg h.empty,decide_eq_true h.empty,h.finish]; rfl
  · rw [present]
    change _ = (Flow.Site.mk 23 (mid false (head s) .src .dst (sizeKey s) (speed s)) 0).eval ((old s true x).withSaved slots)
    have eq : t.image.storage = x.val.d.image.storage := (x.val.valid.packed h.empty).symm
    rw [render,eq,position,amount,rate]; rfl
  · change 1+count x.val.d s ≤ x.val.d.cost+1
    rw [h.count x.val.valid]; omega

private theorem stop : validAt (α:=α) (.loop s false) := by
  intro x _
  have z := last x.property
  refine ⟨?_,by change 1 ≤ x.val.count; omega⟩
  change Flow.End.mk true (out x.val.finish) x.val.x.mem = _
  rw [out,Ring.owner,←x.val.completed z]; rfl

private theorem progress : validAt (α:=α) (.loop s true) := by
  intro x slots
  have go := more x.property
  let next := x.val.next go slots
  have count_ : next.count = x.val.count-1 := x.val.remaining
  refine ⟨⟨_,node next⟩,rfl,rfl,?_,?_⟩
  · rw [present]
    change _ = (Flow.Site.mk 23 (mid true .moved .src' .dst' .sub (.ref .stride)) 0).eval ((env (.loop s true) x).withSaved slots)
    rw [render,count_]; rfl
  · change 1+next.count ≤ x.val.count
    rw [count_]; omega

theorem sound : (scheme (α:=α)).soundFor true := by
  rintro (( _ | _ | ⟨s,_ | _⟩) | ⟨s,_ | _⟩)
  · exact busy
  · exact same
  · exact direct
  · exact enter
  · exact stop
  · exact progress

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
