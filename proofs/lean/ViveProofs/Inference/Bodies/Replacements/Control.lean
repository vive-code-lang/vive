-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Bindings
import ViveProofs.Inference.Bodies.Replacements.Replacement
import ViveProofs.Inference.Bodies.Replacements.Sequence
import ViveProofs.Inference.Bodies.Replacements.Branch
import ViveProofs.Inference.Bodies.Replacements.Count

/-! A lexical body witness extends to a model of every
    probed equation and deferred replacement in the scan.
    Each model of its own edges types the body in full. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

theorem shape (h : Blocks.Shape plan.allowed notes r st) : Step plan st := by
  induction h with
  | ret v => exact returns v
  | binding v _ => exact binding v
  | assignment _ v => exact write v
  | branch cond _ _ left right => exact branches cond (block left) (block right)
  | loop cond _ sub => exact loop cond (block sub)
  | count limit _ sub => exact count limit (block sub)
  | transfer => exact transfer

theorem script {xs : Array Stmt} (h : ∀ st ∈ xs, Blocks.Shape plan.allowed notes r st) : Block plan xs :=
  block (fun st m => shape (h st m))

end ViveProofs.Inference.Bodies.Replacements
