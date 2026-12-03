-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Program

/-! Additional fuel after a terminal return preserves the same frame,
    success flag and heap throughout the complete call stack. -/
namespace ViveProofs.Renderer.Views.Group
open Vive.C.Views.Program

theorem execute_more (done : execute find n w f stack host = .returned ok s m) (le : n ≤ k) :
    execute find k w f stack host = .returned ok s m := by
  induction n generalizing k w f stack with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [execute] at done ⊢
      cases next : advance find w f stack host <;> rw [next] at done
      · exact ih done (by omega)
      · exact done
      · contradiction

theorem invoke_more (done : invoke texts sym n args heap host = .returned ok s m) (le : n ≤ k) :
    invoke texts sym k args heap host = .returned ok s m := by
  simp only [invoke,launch] at done ⊢
  split at done
  · exact execute_more done le
  · contradiction

end ViveProofs.Renderer.Views.Group
