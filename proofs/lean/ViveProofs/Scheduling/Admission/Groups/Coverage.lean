-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Chain

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Order (Watch Plan every)

structure Coverage (p : Checked) (wanted : Watch := every) : Type where
  observes : ∀ pt, wanted pt → ∃ watch, watch pt ∧ Nonempty (Plan p watch)

private def one (plan : Plan p wanted) : Coverage p wanted :=
  ⟨fun _ h => ⟨wanted,h,⟨plan⟩⟩⟩

private def separate (pt : Point) (check : Plan p (· == pt)) (rest : Coverage p (fun i => wanted i && i != pt)) :
    Coverage p wanted where
  observes := by
    intro i h
    by_cases eq : i = pt
    · exact ⟨(· == pt),by simp [eq],⟨check⟩⟩
    · exact rest.observes i (by simp [h,eq])

/-- Try a single chain for the remaining locations. When the
    paths overlap, check one gate separately and try the rest. -/
private def partition (p : Checked) (w : Watch) (pts : List Point) : Result (Coverage p w) :=
  match Order.validate p w with
  | .ok plan => .ok (one plan)
  | .error why =>
    match pts with
    | [] => .error why
    | pt::tail => do
      let check ← Order.validate p (· == pt)
      let more ← partition p (fun i => w i && i != pt) tail
      return separate pt check more

def coverage (p : Checked) : Result (Coverage p) :=
  partition p every (locations p)

theorem Coverage.stable (all : Coverage p) (entry : p.findProc? name = some q) : Stable p q := by
  have found : Machine.findProc p name = .ok q := by unfold Machine.findProc; rw [entry]
  intro args mem path log u run
  apply Observed.coherent
  intro pt
  obtain ⟨w,yes,⟨plan⟩⟩ := all.observes pt rfl
  exact ⟨w,plan,_,yes,Order.collect run (.active (Order.Cursor.entry found (.inr rfl)))⟩

end ViveProofs.Scheduling.Admission.Groups
