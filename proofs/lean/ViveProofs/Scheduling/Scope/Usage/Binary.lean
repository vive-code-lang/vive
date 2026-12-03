-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Host
import ViveProofs.Scheduling.Scope.Usage.Choices

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

set_option maxHeartbeats 300000 in
theorem binary_checks (t : Token) (x y : Expr)
    (a : Checks (ofExpr x) (Elaboration.expression x))
    (b : Checks (ofExpr y) (Elaboration.expression y))
    (aa : short t → ∀ ctx, Checks (ofExpr x) (Elaboration.expression x (some ctx)))
    (bb : short t → ∀ ctx, Checks (ofExpr y) (Elaboration.expression y (some ctx)))
    (l : Checks (ofExpr x) (place x)) (r : Checks (ofExpr y) (place y)) :
    Checks (ofExpr (.binary t x y)) (binaryExpr t x y) := by
  rw [ofExpr]
  unfold binaryExpr short
  simp only [bind_pure,pure_bind]
  split
  · rename_i when_
    apply Checks.before (fresh_still _)
    intro k
    apply Checks.followed (Relates.discard (aa when_ _))
    intro _
    exact optional (bb when_ _) (note_still ..)
  · repeat' first
      | with_reducible apply a
      | with_reducible apply b
      | with_reducible exact l
      | with_reducible exact r
      | test_position
      | usage_step

end ViveProofs.Scheduling.Scope.Usage
