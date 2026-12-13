-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Slots

/-! The initial path either completes or starts the first active
    suffix edit. Each loop iteration applies one edit and advances
    the physical position circularly, reducing the remaining count. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

private def validAt (k : Kind) (s : Phase) :=
  ∀ x : Input α k s, ∀ slots, (scheme k).invariant.progress ⟨_,x⟩ (units k s x) ((dest α k s).destination true (env k s x) slots)

private theorem offered (x : Input α k (.start t)) :
    (env k (.start t) x).value (seed α) = some (Resident.value x.val.item) := seed_value x

private theorem same : validAt (α:=α) k (.start .same) := by
  intro x _
  have eq : target x.val = x.val.deq.len := holds x.property
  refine ⟨?_,by change 1 ≤ k.work x.val+1; omega⟩
  change goal k _ x = _
  rw [goal,short k (Nat.le_of_eq eq),kept (Nat.le_of_eq eq.symm)]
  cases k <;> simp only [Kind.args,←offered x] <;> rfl

private theorem noCut : validAt (α:=α) .cut (.start (.grow b)) := by
  intro x _
  have long := (holds x.property).1
  refine ⟨?_,by change 1 ≤ Kind.cut.work x.val+1; omega⟩
  change goal .cut _ x = _
  rw [goal,truncate,kept (Nat.le_of_lt long)]; rfl

private theorem shrinking : validAt (α:=α) .resize (.start .cut) := by
  intro x _
  have lt : target x.val < x.val.deq.len := holds x.property
  refine ⟨?_,?_⟩
  · change goal .resize _ x = _
    rw [goal,short _ (Nat.le_of_lt lt)]
    simp only [Kind.args,←offered x]; rfl
  · change excess x.val+1 ≤ Kind.resize.work x.val+1
    simp [Kind.work]

private theorem denied : validAt (α:=α) .resize (.start (.grow false)) := by
  intro x _
  obtain ⟨long,failed⟩ := holds x.property
  refine ⟨?_,by change 1 ≤ Kind.resize.work x.val+1; omega⟩
  change goal .resize _ x = _
  have eq : Kind.resize.result x.val = reserve x.val := by simp [Kind.result,Nat.not_le.mpr long,failed]
  rw [goal,eq,failed]
  simp only [Kind.args,←offered x]; rfl

private theorem cut : validAt (α:=α) .cut (.start .cut) := by
  intro x slots
  let run := Run.cut x.val x.property slots
  refine ⟨⟨_,node run⟩,rfl,?_,?_,?_⟩
  · change _ = goal .cut _ x
    rw [goal,truncate]; rfl
  · rw [present]
    change _ = (Flow.Site.mk Kind.cut.pc (mid α .cut .original (.ref .pos) .count) 0).eval
      ((env .cut (.start .cut) x).withSaved slots)
    have gap : run.gap run.i = x.val.deq.image := Ring.no_gap ..
    rw [render,gap]; rfl
  · change 1+excess x.val ≤ excess x.val+1; omega

private theorem fill : validAt (α:=α) .resize (.start (.grow true)) := by
  intro x slots
  obtain ⟨long,ok⟩ := holds x.property
  let r := x.val
  let run := Run.fill r x.property slots
  have rem : run.rem = need r := by change (enlarged r).len-r.deq.len = _; rw [size,Nat.add_sub_cancel_left]
  refine ⟨⟨_,node run⟩,rfl,?_,?_,?_⟩
  · change _ = goal .resize _ x
    rw [goal,accepted long ok]; rfl
  · rw [present]
    change _ = (Flow.Site.mk Kind.resize.pc (mid α .resize .prepared (.ref .pos) .count) 1).eval
      ((env .resize (.start (.grow true)) x).withSaved slots)
    have gap : (run.gap run.i).storage = (reserve r).deq.image.storage := by
      change ((enlarged r).gapAt r.deq.len (enlarged r).len).storage = _
      have fit : r.deq.len ≤ (enlarged r).len := by rw [size]; omega
      rw [(valid (r := r) ok).suffix_gap fit,prior]
    rw [render,gap,rem]; rfl
  · change 1+run.rem ≤ Kind.resize.work r+1
    have h : (reserve r).ok := ok
    rw [rem]; simp [Kind.work,h]; omega

private theorem stop : validAt (α:=α) k (.loop .done) := by
  intro x _
  let r := x.val
  have last : r.i+1=r.r.deq.len := stops _ x.property
  refine ⟨?_,by change 1 ≤ r.r.deq.len-r.i; omega⟩
  change Flow.End.mk true (k.args r.r r.final) r.settled = _
  rw [r.finished last]
  have state := (r.last last).symm
  have item : (env k (.loop .done) x).value (seed α) = some (Resident.value r.r.item) := seed_value x
  cases k <;> simp only [Kind.args,Ring.owner,state,←item] <;> rfl

private theorem location (x : Input α k (.loop (.more b))) :
    (x.val.r.deq.pos (x.val.i+1)).toUInt64 = (env k (.loop (.more b)) x).number (forward b) := by
  have h : decide (x.val.r.deq.pos x.val.i+1=x.val.r.deq.cap) = b := (progresses _ x.property).2
  rw [←x.val.r.valid.step x.val.bounded,Cycle.next]
  cases b
  · rw [if_neg (of_decide_eq_false h)]; rfl
  · rw [if_pos (of_decide_eq_true h)]; rfl

private theorem step : validAt (α:=α) k (.loop (.more b)) := by
  intro x slots
  let run := x.val
  have live : run.i+1 < run.r.deq.len := (progresses _ x.property).1
  let next := run.advance live slots
  have rem : next.rem = run.rem-1 := by change run.r.deq.len-(run.i+1) = run.r.deq.len-run.i-1; omega
  refine ⟨⟨_,node next⟩,rfl,?_,?_,?_⟩
  · exact congrArg (Flow.End.mk true (k.args run.r run.final)) (run.advanced live slots)
  · rw [present]
    change _ = (Flow.Site.mk k.pc (mid α k .next (forward b) .dec) k.changed).eval ((env k (.loop (.more b)) x).withSaved slots)
    rw [render,rem,←location]; cases k <;> rfl
  · change 1+next.rem ≤ run.rem
    rw [rem]; unfold Run.rem; omega

theorem sound (k : Kind) : (scheme (α:=α) k).soundFor true := by
  intro s
  cases s with
  | start t =>
    cases t with
    | same => exact same
    | cut => cases k <;> first | exact cut | exact shrinking
    | grow b =>
      cases k
      · exact noCut
      · cases b <;> first | exact denied | exact fill
  | loop s => cases s <;> first | exact stop | exact step

end Resize

end Vive.Core.Reference.Library.WordDeque
