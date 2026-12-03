-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Edge
import Vive.Compiler.Optimization.Retention

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
private theorem observed (event : Provider.Observed d op s ok t) (apart : y ≠ n) :
    ((if ok then y else n),exitOf ok) ∈ successors (.step op y n) := by
  cases event <;> first | exact edges (.inl rfl) | exact edges (.inr rfl) | skip
  cases ok
  · apply List.mem_append_right
    simp [extra,apart,exitOf]
  · exact edges (.inl rfl)

private theorem scheduled {p : CheckedProc} {pc : Nat} (site : p.code[pc]? = some (.step op y n))
    (obs : Provider.Observed d op s ok t) : Step plan p pc s (if ok then y else n) t := by
  have no : ¬relevant op := by cases obs <;> simp [relevant]
  by_cases merge : y = n
  · subst n
    cases ok
    · by_cases can : op.canTakeFailure
      · exact outside site (edges (.inr can)) no (fun _ => scheduled_held obs)
      have still : t = s := by cases obs <;> rfl
      exact outside (ok := true) site (edges (.inl rfl)) no (by simp [still])
    · exact outside site (edges (.inl rfl)) no (fun _ => scheduled_held obs)
  · exact outside site (observed obs merge) no (fun _ => scheduled_held obs)

private theorem denial (h : MayDeny op) : ¬relevant op ∧ op.canTakeFailure := by
  cases h <;> exact ⟨by simp [relevant],rfl⟩

private theorem localStep (step : CallFrame.Step plan q policy pc s dst t) : Step plan q pc s dst t := by
  cases step with
  | jump atPC => exact jump atPC
  | op atPC raw => exact actual atPC raw
  | denied atPC may =>
    obtain ⟨opaque_,allow⟩ := denial may
    exact outside (ok := false) atPC (edges (.inr allow)) opaque_ (fun _ _ => rfl)
  | scheduled atPC obs => exact scheduled atPC obs
  | call atPC _ keep => exact outside atPC (edges (.inr rfl)) (by simp [relevant]) keep

private theorem translated (trace : Vive.Analysis.Visit (CallFrame.SizedStep plan q policy) start pc s) :
    Vive.Analysis.Visit (Step plan q) start pc s := by
  induction trace with
  | entry => exact .entry
  | next _ step ih => exact .next ih (localStep step.1)

theorem visits (accepted : CallFrame.validates p plan)
    (history : Provider.History p policy supply q start pc s) : Vive.Analysis.Visit (Step plan q) start pc s :=
  translated (CallFrame.suppliedSizedVisit accepted history)

abbrev Mode := Vive.Compiler.Optimization.Assumptions
abbrev retention (p : Checked) (mode : Mode) := (Vive.Compiler.Optimization.preserved p mode).get

theorem under {mode : Mode} (history : Provider.History p policy (mode.grant p) q start pc s) :
    Vive.Analysis.Visit (Step (retention p mode) q) start pc s :=
  translated (Vive.Compiler.Optimization.visited history)

theorem serial (accepted : CallFrame.validates p plan) (history : History p policy q start pc s) :
    Vive.Analysis.Visit (Step plan q) start pc s :=
  visits accepted (Provider.History.lift (supplied := fun _ _ _ _ => False) history)

end ViveProofs.Optimization.WordFacts.Physical
