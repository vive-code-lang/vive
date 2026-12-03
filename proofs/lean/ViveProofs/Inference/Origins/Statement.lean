-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Introductions
import ViveProofs.Inference.Origins.Branches
import ViveProofs.Inference.Origins.Tasks

/-! The lexical effects of all statement forms and complete blocks in the production solver. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

theorem statement (st : Stmt) (cap : Bool) (visit : Visit) (ih : Smaller r st visit) (cover : Covers r bs st) :
    Achieves r bs (nextScope bs st) (Elaboration.statement st cap (fun xs _ => visit xs)) := by
  cases st
  case taskScope => exact task cover ih
  case bind => exact binding cover
  case usingOwner => exact owner cover
  case capture => exact capture cover
  case unpack => exact destruct cover
  case patternBind => exact pattern_bind cover ih
  case branch => exact condition cover ih
  case loop => exact repeated cover ih
  case count => exact counted cover ih
  case matchValue => exact matched cover ih
  case' ret site value => cases value
  all_goals unfold Elaboration.statement nextScope
  all_goals source_pass cover

theorem statements (xs : Array Stmt) (top : Bool) (src : Whole r bs xs.toList) :
    Achieves r bs (visibleAfter bs xs.toList) (Elaboration.statements xs top) := by
  induction xs,top using Elaboration.statements.induct generalizing bs with
  | case1 xs top ih =>
    unfold Elaboration.statements
    apply outgoing
    · apply each src.along
      intro st mem state env known
      have visit : Smaller r st (fun b => Elaboration.statements b) := ih st mem
      have law (flag) := statement st flag _ visit known
      cases state
      repeat' first
        | (solve | apply proceed (law _); intro _; exact yield_ok _)
        | with_reducible apply rejected
        | (with_reducible apply proceed (mid := env) Relates.get; intro _)
        | simp only [pure_bind]
        | split
    · intro state
      cases state
      exact Relates.pure _

/-- Every new origin is justified by an exact lexical path through
    the supplied statements. Visibility at the block's exit is the
    sequence of its outer bindings applied to the initial scope. -/
theorem block_source (input : visible q bs) (run : Reads (Elaboration.statements xs top) q v z) :
    visible z (visibleAfter bs xs.toList) ∧ ∀ k t, z.origins[k]? = some t → q.origins[k]? = some t ∨ Block bs xs.toList k t := by
  let r : Origin := fun k t => q.origins[k]? = some t ∨ Block bs xs.toList k t
  have h : Whole r bs xs.toList := fun _ _ edge => .inr edge
  have prior : Agrees r bs q := ⟨input,fun _ _ known => .inl known⟩
  have done := (statements _ _ h).success run prior
  exact ⟨done.lookup,done.sources⟩

end ViveProofs.Inference.Origins
