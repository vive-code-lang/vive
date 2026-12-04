-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Starting.Completion

/-!
# Restriction to successful creation

The independent-choice certificate subsumes the original order
certificate at the same budget. At a valid state any productive
lane remains productive when its creation decision is fixed to
success. A mandatory refusal is then unreachable.
-/
namespace Vive.C.Service.Body.Scheduling.Starting

open Vive.Runtime.Service (RunOptions)

@[simp] theorem packed_attempt (b : Bool) :
    attempt defs cfg .either s (packed (i,b)) = attempt defs cfg b s i := by
  simp only [attempt,look,unpack]
  rfl

private theorem forced {profile : Profile}
    (ok : Resolves defs cfg .either (profile.goal defs main expected .either) n s) (alive : Failure.halted s = false) :
    Resolves defs cfg true (profile.goal defs main expected) n s := by
  induction ok with
  | settled safe quiet out =>
    refine .settled (Profile.creation safe true).1 (fun i => by simpa using quiet (packed (i,true))) ?_
    change (Failure.halted _ || matching main expected _) = true at out
    simpa only [alive,Bool.false_or] using out
  | work safe valid ready _ ih =>
    obtain ⟨secure,rule⟩ := Profile.creation safe true
    refine .work secure (fun i => by simpa using valid (packed (i,true))) ?_ ?_
    · obtain ⟨t,lane,seen⟩ := ready
      let i := (Starts.either.select lane).1
      obtain ⟨z,ran⟩ := valid.enabled (i := packed (i,true)) seen (by rw [unpack])
      exact ⟨z,i,by simpa using ran⟩
    · rintro t ⟨k,got⟩
      have step_ := fired got
      refine ih t ⟨packed (k,true),by simpa⟩ ?_
      simpa [Failure.refused,alive] using rule _ _ _ step_

theorem Plan.fixed (ok : Plan defs cfg main expected budget profile) :
    Resolved defs cfg main expected budget profile := by
  obtain ⟨a,start,ready⟩ := ok
  exact ⟨a,start,forced ready rfl⟩

end Vive.C.Service.Body.Scheduling.Starting
