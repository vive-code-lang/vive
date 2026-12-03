-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Syntax
import ViveProofs.Scheduling.Scope.Usage.Iteration
import ViveProofs.Scheduling.Scope.Usage.Solver

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open scoped ViveProofs.Scheduling.Scope.Usage

theorem Checks.inspect {m : Solve α} {f : α → Solve β} (pre : Still m keep) (fact : Yields valid m)
    (post : ∀ x, valid x → Checks p (f x) keep) : Checks p (m >>= f) keep := by
  constructor
  intro _ _ _ ok
  obtain ⟨x,_,read,next⟩ := (reads_bind ..).mp ok
  simpa only [before_idle] using (pre.success read).followed ((post x (fact.success read)).success next)

private theorem literal (ok : Reads (physical e n msg) s true t) : ofExpr e = idle := by
  unfold physical at ok
  split at ok
  · simp [ofExpr]
  · split at ok
    · simp [ofExpr]
    · cases ok

/-- A physical literal needs no recursive value elaboration.
    Its lexical observation path is empty. -/
theorem tested {f : Bool → Solve α}
    (yes : ofExpr e = idle → Checks p (f true) keep) (no : Checks p (f false) keep) :
    Checks p (physical e n msg >>= f) keep := by
  apply Checks.inspect (physical_still ..) (valid := fun b => b = true → ofExpr e = idle)
  · exact ⟨fun h hit => literal (hit ▸ h)⟩
  · intro b ok
    cases b
    · exact no
    · exact yes (ok rfl)

theorem index_checks (use_ : Checks (ofExpr e) action) : Checks (ofExpr e) (indexValue e action) := by
  unfold indexValue
  apply tested
  · intro silent
    simp only [silent,↓reduceIte]
    preserve
  · simp only [Bool.false_eq_true,↓reduceIte]
    repeat' first | exact use_ | usage_step

theorem window_checks (use_ : Checks (ofExpr e) action) : Checks (ofExpr e) (windowBound env e action) := by
  unfold windowBound
  split
  · apply tested
    · intro silent
      simp only [silent,↓reduceIte]
      preserve
    · simp only [Bool.false_eq_true,↓reduceIte]
      repeat' first | exact use_ | usage_step
  · repeat' first | exact use_ | usage_step

end ViveProofs.Scheduling.Scope.Usage
