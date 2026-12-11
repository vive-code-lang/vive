-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.State

/-! Protocol steps include waiting, transmission and cancellation. Bank
    steps include updating the allocator and releasing the frame. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation World Task)

theorem protocol (s : Activations p scope a b)
    (yes : Site p scope a.frame.proc b.frame.proc i j)
    (no : Site p scope a.frame.proc b.frame.proc k l) :
    Advance p scope Eq (Scheduler.runProtocol cfg a w op i k) (Scheduler.runProtocol cfg b w op j l) := by
  cases s with
  | at_ here saved =>
    unfold Scheduler.runProtocol
    dsimp only
    split
    case' h_1 => apply Results.shared; intro _
    all_goals
      simp only [pure_bind]
      split
      · rfl
      · exact ⟨.active (.at_ here saved),rfl⟩
      · rename_i ok next shared _
        cases ok
        · exact ⟨.active (.at_ no saved),rfl⟩
        · simp only [↓reduceIte]
          first
          | exact ⟨.active (.at_ yes saved),rfl⟩
          | split
            · exact ⟨.active (.at_ yes saved),rfl⟩
            · rfl

theorem bank (s : Activations p scope a b)
    (yes : Site p scope a.frame.proc b.frame.proc i j)
    (no : Site p scope a.frame.proc b.frame.proc k l) :
    Advance p scope Eq (Scheduler.runBank cfg a w op i k) (Scheduler.runBank cfg b w op j l) := by
  cases s with
  | at_ here saved =>
    unfold Scheduler.runBank
    dsimp only
    split
    · rename_i ok rows _
      cases ok
      · exact ⟨.active (.at_ no saved),rfl⟩
      · simp only [↓reduceIte]
        cases op
        case cleanup =>
          simp only [pure_bind,Scheduler.sweep,ValueInputs.foldBanks,here.header.2.2.2]
          exact ⟨.active (.at_ yes saved),rfl⟩
        all_goals
          simp only [pure_bind]
          repeat' first | exact ⟨.active (.at_ yes saved),rfl⟩ | rfl | contradiction | split
    · rfl

end Vive.Compiler.Correspondence.Scheduling
