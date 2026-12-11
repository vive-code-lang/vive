-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine

namespace Vive.Core.Reference.Machine

/-- A span of instructions for which Reference itself determines every step. -/
inductive Span (p : Checked) (policy : RunPolicy) : Nat → Next → Next → Prop where
  | nil : Span p policy 0 x x
  | next (actual : advance p policy f ks m = .ok y) (rest : Span p policy n y z) :
      Span p policy (n+1) (.next f ks m) z

theorem Span.append (a : Span p policy n x y) (b : Span p policy k y z) : Span p policy (n+k) x z := by
  induction a with
  | nil => simpa using b
  | next h _ ih => simpa only [Nat.succ_add] using Span.next h (ih b)

/-- A span ending at a live frame cannot pass through a stop. -/
theorem Span.uncons (path : Span p policy (n+1) (.next f ks m) (.next g ps mem)) :
    ∃ a stack mid, advance p policy f ks m = .ok (.next a stack mid) ∧
      Span p policy n (.next a stack mid) (.next g ps mem) := by
  cases path with
  | @next _ _ _ y _ _ edge rest =>
    cases y with
    | stop => cases rest
    | next => exact ⟨_,_,_,edge,rest⟩

/-- Deduct exactly the instructions in the span from the remaining budget. -/
theorem Span.exec_eq (path : Span p policy steps (.next f ks m) (.next g ps n)) :
    exec p policy (steps+fuel) f ks m = exec p policy fuel g ps n := by
  induction steps generalizing f ks m with
  | zero => cases path; rw [Nat.zero_add]
  | succ _ ih =>
    obtain ⟨_,_,_,edge,rest⟩ := path.uncons
    rw [Nat.succ_add,Machine.exec,edge]
    exact ih rest

/-- Stopping within the budget discards any remaining fuel. -/
theorem Span.exec_stop (path : Span p policy steps (.next f ks m) (.stop out after))
    (bound : steps ≤ fuel) : exec p policy fuel f ks m = .ok (out,after) := by
  induction fuel generalizing steps f ks m with
  | zero => cases Nat.le_zero.mp bound; cases path
  | succ n ih =>
    cases path with
    | @next _ _ _ y _ _ ran rest =>
      rw [exec,ran]
      cases y with
      | stop => cases rest; rfl
      | next => exact ih rest (by omega)

end Vive.Core.Reference.Machine
