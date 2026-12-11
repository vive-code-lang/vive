-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Action

/-! Eligible workers follow the same control path across arbitrary
    byte stores. Their selected writes compose in schedule order. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference

private theorem selected (valid : (thread a).eligible) (ran : Scheduler.active p cfg policy a w = .ok (t,v)) (m : Memory) :
    Interference.advance p cfg policy (thread a) m = .ok (job t,apply m (thread a).write) ∧
      v.memory = apply w.memory (thread a).write := by
  have supported : Interference.supports (thread a) := by
    cases pc : a.frame.proc.code[a.frame.pc]? <;>
      simp only [Thread.eligible,Interference.supports,thread,pc,Option.any] at valid ⊢
    · contradiction
    · exact Interference.supported valid
  have step := Interference.active supported ran
  exact ⟨Interference.replay valid step m,Interference.vary valid step⟩

private theorem Local.valid (h : Local p cfg policy P a t) : P a := by cases h; assumption

private theorem Local.predicts (h : Local p cfg policy P a t) (valid : a.eligible) (m : Memory) :
    Interference.advance p cfg policy a m = .ok (t,apply m a.write) := by
  cases h with | take ran _ => exact (selected valid ran m).1

theorem determines : Determines (Local p cfg policy (fun a => a.eligible)) (Local p cfg policy P) := by
  intro a u v first other
  exact congrArg Prod.fst (Except.ok.inj ((other.predicts first.valid {}).symm.trans (first.predicts first.valid {})))

def fields (xs : List Thread) := xs.filterMap Thread.write

def perform (xs : List Field) (m : Memory) := xs.foldl (fun store x => x.apply store) m

theorem Effects.performs (steps : Effects p cfg policy w xs z) (eligible : ∀ x ∈ xs, x.eligible) :
    z.memory = perform (fields xs) w.memory := by
  induction steps with
  | nil => rfl
  | @next a w t v xs z ran _ ih =>
    have first := (selected (eligible _ List.mem_cons_self) ran w.memory).2
    rw [ih (fun x h => eligible x (List.mem_cons_of_mem _ h)),first]
    cases h : (thread a).write <;> simp [fields,perform,apply,h]

end ViveProofs.Concurrency.Confluence
