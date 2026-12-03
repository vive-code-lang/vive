-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Provider

/-! Transition names for lock and channel protocol effects.
    All other labels have an unknown wait unless marked nowait. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core.Effects (Wait)

def Role (s : String) : Wait → Prop
  | .immediate => s = "pure"
  | .newLock => s = "lock.new"
  | .lock => s = "lock.acquire"
  | .unlock => s = "lock.release"
  | .open => s = "channel.open"
  | .send => s = "channel.send" ∨ s = "channel.select"
  | .receive => s = "channel.recv" ∨ s = "channel.offer"
  | .closeSend => s = "channel.end_send"
  | .closeReceive => s = "channel.end_recv"
  | .unknown => s ∉ ["pure","lock.new","lock.acquire","lock.release","channel.open","channel.send",
                     "channel.select","channel.recv","channel.offer","channel.end_send","channel.end_recv"]

theorem role_iff : Wait.parse s = k ↔ Role s k := by
  constructor
  · rintro rfl; unfold Wait.parse; split <;> simp_all [Role]
  · intro h
    cases k <;> simp only [Role] at h
    case unknown =>
      unfold Wait.parse
      split <;> simp_all
    case send | receive => rcases h with rfl | rfl <;> rfl
    all_goals cases h; rfl

end ViveProofs.CoreSyntax.Physical.Provider
