-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Bounds
import ViveProofs.Effects.Generation.Folding

/-! Literal operands restrict transport, and stored or folded constants
    constrain the nominal interval. Each update preserves the
    representable bounds of the published numeric requirements. -/

namespace ViveProofs.Inference.Package.Intervals

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads reads_bind finish_iff)
open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

private def Keeps (c d : Constants) := Bounds c.needs → Bounds d.needs
private instance : Std.Refl Keeps := ⟨fun _ => id⟩
private instance : Trans Keeps Keeps Keeps := ⟨fun h k => k ∘ h⟩
private abbrev Bounded (op : Constants.Fold α) := Relates Keeps op

attribute [local effect_steps] Relates.lift Relates.pure Relates.get

local macro "preserve" : tactic => `(tactic|
  repeat' first
    | exact id
    | exact fun h => Bounds.carrier h _
    | exact fun h => Bounds.containing h _
    | flow_step Relates.bind)

@[local effect_steps] private theorem value (e v check) : Bounded (Constants.finish e v check) := by
  unfold Constants.finish
  preserve

@[local effect_steps] private theorem literal (e n) : Bounded (Constants.literal e n) := by
  unfold Constants.literal
  preserve

private theorem readers :
    (∀ e, Bounded (Constants.foldExpr e)) ∧ (∀ b, Bounded (Constants.foldBlock b)) := by
  apply Constants.foldExpr.mutual_induct
    (fun e => Bounded (Constants.foldExpr e)) (fun b => Bounded (Constants.foldBlock b))
  all_goals intros
  all_goals first | unfold Constants.foldExpr | unfold Constants.foldBlock
  all_goals preserve
  all_goals simp only [Bounded] at *
  all_goals solve_by_elim only [*]

theorem folded_bounds (ok : constants c body = .ok d) (h : Bounds c.needs) : Bounds d.needs := by
  unfold constants at ok
  obtain ⟨⟨_,out⟩,read,k⟩ := Vive.Core.Result.bind_ok ok
  cases k
  exact (readers.2 body).success (finish_iff.mp read) h

end ViveProofs.Inference.Package.Intervals
