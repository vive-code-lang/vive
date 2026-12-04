-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Session

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

namespace Session
open Scheduler (Task World)

variable (e : Session σ)

def play (t : Task) (s : World × σ) (b : Bits) : List Nat → Result (Task × (World × σ) × Bits)
  | [] => .ok (t,s,b)
  | i :: ts => do
    let (u,z) ← e.step i s t b
    play u z (b.next (asked i t)) ts

abbrev playback := e.play e.start e.initial

theorem played : e.play t s b ts = .ok (u,z,r) ↔ e.follows t s b ts u z r := by
  constructor
  · intro run
    induction ts generalizing t s b with
    | nil => cases run; exact .nil
    | cons i xs ih =>
      obtain ⟨⟨_,_⟩,step_,more⟩ := Result.bind_ok run
      exact .cons step_ (ih more)
  · intro path
    induction path with
    | nil => rfl
    | @cons i s t b _ _ _ _ _ _ step _ ih =>
      change e.step i s t b = _ at step
      rw [play,step]; exact ih

end Session

end ViveProofs.Scheduling.Admission.Dynamic
