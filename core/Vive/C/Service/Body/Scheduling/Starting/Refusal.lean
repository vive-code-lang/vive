-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Starting.Execution

/-!
# Exact cause and timing of an early native process exit

The condition on the operating system concerns only the creation
attempts reached at mandatory forks. A refusal there ends the
process at that turn. All other outcomes remain available to
the scheduler, including serial fallback after pthread failure.
-/
namespace Vive.C.Service.Body.Scheduling.Starting

open Vive.Runtime.Service (RunOptions)

open Failure

def Rejected (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (pick : Decisions) (i : Nat) (g : Granularity := .effect) :=
  ∃ s, run defs cfg main pick i g = some s ∧ refused s (pick i)

def Supplied (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (pick : Decisions) (g : Granularity := .effect) :=
  ∀ i, ¬Rejected defs cfg main pick i g

variable {pick : Decisions} {defs : Definitions} {cfg : RunOptions} {main : Wrapper} {profile : Profile}

theorem created (lanes : Nat → Nat) : Supplied defs cfg main (fun i => (lanes i,true)) g := by
  rintro i ⟨s,_,h⟩
  simp [refused] at h

private theorem fresh (ran : run defs cfg main pick 0 g = some s) : halted s = false := by
  change (defs.start main.input).map (bootAt g) = some s at ran
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some'.mp ran
  rfl

private theorem follows (h : Rule defs s decision.2) (ran : forward defs cfg decision s = some t) :
    halted t = (halted s || refused s decision) := by
  unfold forward at ran
  split at ran
  · cases Option.some.inj ran
    rw [never_stopped (by assumption)]
    simp
  · exact h _ _ _ ran

namespace Plan
variable (ok : Plan defs cfg main wanted budget profile)
include ok

theorem refused_iff (out : run defs cfg main pick k profile.granularity = some s) :
    halted s ↔ ∃ i < k, Rejected defs cfg main pick i profile.granularity := by
  induction k generalizing s with
  | zero => simp [fresh out]
  | succ k ih =>
    obtain ⟨t,before,plan⟩ := ok.throughout pick k
    rw [onward before] at out
    have seen := follows (Profile.creation plan.invariant (pick k).2).2 out
    have this_ : refused t (pick k) ↔ Rejected defs cfg main pick k profile.granularity := by
      simp [Rejected,before]
    rw [seen,Bool.or_eq_true,ih before,this_]
    constructor
    · rintro (⟨j,lt,h⟩|hit)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,hit⟩
    · rintro ⟨j,lt,hit⟩
      by_cases eq : j = k
      · subst j; exact .inr hit
      · exact .inl ⟨j,by omega,hit⟩

theorem failure (reject : Rejected defs cfg main pick i profile.granularity) (seen : i < k) :
    ∃ w, run defs cfg main pick k profile.granularity = some (.exit 70,w) := by
  obtain ⟨⟨t,w⟩,run_,_⟩ := ok.throughout pick k
  have eq : t = .exit 70 := exit_iff.mp ((ok.refused_iff run_).mpr ⟨i,seen,reject⟩)
  exact ⟨w,eq ▸ run_⟩

theorem safe (given : Supplied defs cfg main pick profile.granularity)
    (seen : run defs cfg main pick k profile.granularity = some s) : ¬halted s := by
  intro fail
  obtain ⟨i,_,no⟩ := (ok.refused_iff seen).mp fail
  exact given i no

end Plan

end Vive.C.Service.Body.Scheduling.Starting
