-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Unary
import ViveProofs.Inference.Bodies.Occurrences.Logic
import ViveProofs.Inference.Bodies.Occurrences.Equality
import ViveProofs.Inference.Bodies.Occurrences.Arithmetic
import ViveProofs.Inference.Bodies.Occurrences.Conversion

/-! Every successful ordinary expression read assigns
    precisely the occurrence types of its source rule in
    every model, including its binding and callee sites. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

theorem reader (source : Term plan.allowed e) : Reader plan e := by
  induction source with
  | literal => exact literal.reader .literal
  | boolean => exact boolean.reader .boolean
  | name => exact name.reader .name
  | unary op a ih => exact Core.reader (unary ih) (.unary op a)
  | binary op a b l r => exact Core.reader (numeric op l r) (.binary op a b)
  | predicate op a b l r =>
    rcases op with op|op
    · exact Core.reader (logical op l r) (.predicate (.inl op) a b)
    · exact Core.reader (equality op l r) (.predicate (.inr op) a b)
  | call head args ih => exact Core.reader (selected head (fun a h => ⟨args a h,ih a h⟩)) (.call head args)

end ViveProofs.Inference.Bodies.Occurrences
