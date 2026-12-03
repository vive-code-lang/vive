-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

/-! A run policy is observed through dispatch admission and allocator
    requests. Recording each response permits symbolic execution
    under all policies consistent with the responses so far. -/
namespace Vive.Core.Reference.Policy
open Vive.Core Reference

inductive Question where
  | fixed
  | admit
  | request (capacity attempt : Nat)
  deriving DecidableEq

def Question.answer (p : RunPolicy) : Question → Bool
  | .fixed => true
  | .admit => p.admitParallel
  | .request total attempt => total ≤ p.maxElements && p.denyAttempt != some attempt

def demand (m : Memory) (n : Nat) := if n == 0 then Question.fixed else .request (m.held+n) m.attempts

theorem agrees (same : (demand m n).answer p = (demand m n).answer q) :
    Reference.request p m n = Reference.request q m n := by
  unfold demand at same
  unfold Reference.request
  by_cases zero : n == 0
  · simp [zero]
  · simp only [zero,Bool.false_eq_true,if_false,Question.answer] at same
    simp only [zero,Bool.false_eq_true,if_false,same]

end Vive.Core.Reference.Policy
