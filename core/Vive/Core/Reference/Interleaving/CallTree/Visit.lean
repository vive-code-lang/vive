-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Active

/-! The selected worker produces the recorded operation. This
    projection covers arbitrary tick order and per-launch decisions. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

variable {a : Activation} {w : World}

theorem advance (run : Hosted.advance d p cfg policy a (w,h) = .ok (t,v,k)) :
    ∃ xs, Edge o d p policy (.active a) w.memory h xs t v.memory k := by
  unfold Hosted.advance Except.map at run
  split at run <;> try contradiction
  rename_i r _
  have event := r.property
  rw [Except.ok.inj run] at event
  exact activity event

theorem select (run : Hosted.select d p cfg policy admit a (w,h) = .ok (t,v,k)) :
    ∃ xs, Edge o d p policy (.active a) w.memory h xs t v.memory k := by
  unfold Hosted.select at run
  split at run
  · rename_i y n site
    split at run
    · rename_i denied
      simp only [Bool.true_and,Bool.and_eq_true,Bool.not_eq_true'] at denied
      have move : Scheduler.active p cfg {policy with admitParallel := false} a w =
          .ok (.active {a with frame := {a.frame with pc := n}},w) := by
        simp [Scheduler.active,hit site,denied.1,pure,Except.pure]
      rw [move] at run
      cases run
      exact ⟨_,.execute (hit site) (.denied rfl) rfl rfl⟩
    · exact advance run
  · exact advance run

theorem visit (run : Hosted.step d p cfg policy tick (w,h) t admit = .ok (u,v,k)) :
    ∃ xs, Edge o d p policy t w.memory h xs u v.memory k := by
  induction t generalizing tick u v k with
  | active _ => exact select run
  | returned => cases run; exact ⟨_,.same⟩
  | joining _ _ _ l r il ir =>
    rw [Hosted.step,Scheduler.visit.eq_def] at run
    dsimp only at run
    split at run
    · cases run; exact ⟨_,.faultLeft⟩
    · cases run; exact ⟨_,.faultRight⟩
    · obtain ⟨_,_,done⟩ := Result.bind_ok run
      cases done
      exact ⟨_,.joined⟩
    · split at run
      all_goals try split at run
      all_goals
        obtain ⟨⟨_,_,_⟩,performed,done⟩ := Result.bind_ok run
        cases done
        first
        | obtain ⟨_,one⟩ := il performed; exact ⟨_,.left one⟩
        | obtain ⟨_,one⟩ := ir performed; exact ⟨_,.right one⟩

end Vive.Core.Reference.Interleaving.CallTree
