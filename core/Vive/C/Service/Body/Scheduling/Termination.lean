-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Trajectories
import Vive.C.Service.Body.Scheduling.Waiting
import Vive.C.Service.Body.Scheduling.Fairness

/-!
# Reaching a stable state

A recurrent selector eventually takes a moving turn whenever the
current state offers one. Each move reduces the stored budget by at
least one selector period. A prompt selector, including the stock
sequence, reaches its stable state within that budget.
-/
namespace Vive.C.Service.Body.Scheduling


open Runtime.Service (RunOptions)

def Stable (defs : Definitions) (cfg : RunOptions) (started : Starts) (ticks : Nat → Nat)
    (i d : Nat) (s t : State) :=
  ∀ more, walk defs cfg started ticks i (d+more) s = some t

theorem Stable.at (stable : Stable defs cfg started ticks i d s t) (enough : d ≤ k) :
    walk defs cfg started ticks i k s = some t := by
  rw [←Nat.add_sub_of_le enough]
  exact stable _

theorem Resolves.settles {started : Starts} (ok : Resolves defs cfg started goal n s) (fair : Recurrent (started.lanes ticks)) (i : Nat) :
    ∃ delay t, (Prompt (started.lanes ticks) → delay ≤ n) ∧ Quiet defs cfg started t ∧ goal.finish t ∧
      Stable defs cfg started ticks i delay s t := by
  induction ok generalizing i with
  | settled _ idle hits =>
    exact ⟨0,_,fun _ => Nat.zero_le _,idle,hits,fun _ => idle.walk⟩
  | @work s n _ valid ready _ ih =>
    obtain ⟨target,lane,hit⟩ := ready
    obtain ⟨gap,fast,low⟩ := fair.hits s.1.depth i (started.select lane).1
    obtain ⟨_,enabled⟩ := valid.enabled (i := ticks (i+gap)) hit low
    obtain ⟨d,small,t,progress,shift⟩ := first valid enabled
    obtain ⟨remaining,u,tail,idle,hits,done⟩ := ih t progress (i+d)
    refine ⟨d+remaining,u,?_,idle,hits,?_⟩
    · intro prompt
      have now := fast prompt
      have later := tail prompt
      unfold Task.width
      omega
    · intro more
      rw [Nat.add_assoc,shift]
      exact done more

theorem Resolves.by_budget {started : Starts} (ok : Resolves defs cfg started goal n s) (fair : Prompt (started.lanes ticks)) (i : Nat) :
    ∃ t, Quiet defs cfg started t ∧ goal.finish t ∧ Stable defs cfg started ticks i n s t := by
  obtain ⟨d,t,bound,idle,hits,stable⟩ := ok.settles fair.recurrent i
  have := bound fair
  exact ⟨t,idle,hits,fun _ => stable.at (by omega)⟩

end Vive.C.Service.Body.Scheduling
