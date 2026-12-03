-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Specification.Total

namespace ViveProofs.Specification
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence

theorem step_of_advance (ran : advance p policy f ks m = .ok next)
    (step : Provider.Step p policy oracle f ks m state other final) :
    other = next ∧ final = state := by
  cases step with
  | ordinary h => exact ⟨Except.ok.inj (h.symm.trans ran),rfl⟩
  | foreign h => exact (h.no_ordinary policy next ran).elim

/-- An ordinary return or fault from the executable machine establishes
    total correctness at this input for every provider oracle. An ordinary
    step is deterministic and excludes an external dispatch at that site. -/
theorem Total.of_exec (ran : exec p policy fuel f ks m = .ok (stop,after))
    (done : post (Link.outcome stop) after state) : Total p policy oracle post f ks m state := by
  induction fuel generalizing f ks m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨next,step,rest⟩ := Result.bind_ok ran
    refine .live ⟨next,state,.ordinary step⟩ ?_ ?_
    · intro out m' final h
      obtain ⟨rfl,rfl⟩ := step_of_advance step h
      obtain ⟨rfl,rfl⟩ := Except.ok.inj rest
      exact done
    · intro g ls m' final h
      obtain ⟨rfl,rfl⟩ := step_of_advance step h
      exact ih rest

/-- A functional proof over the selected executable transfers to the
    corresponding retained source definition, including termination. -/
theorem correct_of_exec {v : Selection.Validation src linked graph named root} (c : Whole.Certificate catalog v)
    (found : graph.findProc? root = some q) (ran : exec graph policy fuel (frame q args) [] m = .ok (stop,after))
    (done : post (Link.outcome stop) after host) : Correct c.meaning root policy oracle args m host post :=
  (total_iff c).mpr ⟨q,found,Total.of_exec ran done⟩

end ViveProofs.Specification
