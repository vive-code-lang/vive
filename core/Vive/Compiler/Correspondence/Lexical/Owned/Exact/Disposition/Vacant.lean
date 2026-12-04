-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Survey

/-! A caller with no remaining disposal cells needs an empty
    source reservation at the faulting target. Inspect the paths
    of the source survey and the operands at matching calls. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Owned
namespace Exact
namespace Disposition
open Core Reference Marked

private def empty (want : Target) : Protocol → Bool
  | .call n vs k => (n != want || vs.isEmpty) && empty want (k true) && empty want (k false)
  | .test _ k => empty want (k true) && empty want (k false)
  | _ => true

private theorem read_empty {q : Protocol} (h : empty want q) (vs : List Exchange) (env : Tape) :
    (read want env q vs).getD [] = [] := by
  induction q generalizing env vs with
  | call n args next ih =>
    simp only [empty,Bool.and_eq_true,Bool.or_eq_true] at h
    cases vs with
    | nil =>
      by_cases same : want = n
      · have no : args = [] := by simpa [same] using h.1.1
        simp [read,no,same]
      · simp [read,same]
    | cons x xs =>
      rw [read]
      split
      · apply ih; cases x.ok <;> first | exact h.1.2 | exact h.2
      · rfl
  | test t k ih =>
    have yes := Bool.and_eq_true_iff.mp h
    rw [read]
    cases seen : t.value env
    · rfl
    · rename_i b
      exact ih b (by cases b <;> first | exact yes.1 | exact yes.2) vs env
  | free | unsupported | enter | again | returns => simp [read]

def vacant (p : Program) (caller : String) (target : Target) :=
  (survey p caller).all (empty target)

theorem unheld (free : vacant p caller target) : lexical p caller env target xs = [] := by
  unfold lexical collect
  cases h : survey p caller with
  | none => rfl
  | some v =>
    have ok : empty target v := by simpa [vacant,h] using free
    simp [read_empty ok]

end Disposition
end Exact
end Owned

end Vive.Compiler.Correspondence.Lexical
