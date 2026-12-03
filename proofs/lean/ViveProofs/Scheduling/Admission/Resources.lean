-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Machine

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation)

namespace Mask
variable {a : Activation}

theorem binds {r : Result α} {f : α → Result β} {g : α → Result γ} {k : β → γ}
    (h : ∀ v, g v = (f v).map k) : (r >>= g) = (r >>= f).map k := by
  cases r with
  | error => rfl
  | ok v => exact h v

theorem bank (ds : Mask) : Scheduler.runBank cfg (ds.leaf a) w op y n =
    (Scheduler.runBank cfg a w op y n).map ds.pair := by
  simp only [Scheduler.runBank,leaf,frame_proc,frame_slots,declaration]
  split
  · rename_i ok rows _
    cases ok
    · rfl
    · simp only [↓reduceIte]
      cases op
      case cleanup => apply binds; intro value; rfl
      all_goals repeat' first | rfl | contradiction | split
  · rfl

theorem protocol (ds : Mask) : Scheduler.runProtocol cfg (ds.leaf a) w op y n =
    (Scheduler.runProtocol cfg a w op y n).map ds.pair := by
  simp only [Scheduler.runProtocol,leaf,frame_proc,frame_slots]
  split
  case' h_1 => apply binds; intro value
  all_goals
    simp only [pure_bind]
    split
    · rfl
    · rfl
    · rename_i ok next shared _
      cases ok
      · rfl
      · simp only [↓reduceIte]
        repeat' first | rfl | contradiction | split

end Mask

end ViveProofs.Scheduling.Admission
