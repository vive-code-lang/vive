-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Nested

/-! Binding statements introduce their written declarations after checking their operands and alternatives. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

variable {visit : Visit}

local macro "next_binding" : tactic => `(tactic|
  first
    | with_reducible apply reject
    | with_reducible apply failure
    | (with_reducible apply incoming; case h => solve | keeps_origins)
    | with_reducible apply Relates.choose
    | (intro)
    | split)

local macro "introduce_binding " authored:ident : tactic => `(tactic|
  repeat' first
    | (solve | with_reducible apply outgoing (bind_at $authored); intro _; keeps_origins)
    | (solve | with_reducible apply bind_at $authored)
    | next_binding)

theorem binding (cover : Covers r bs (.bind tok ann e)) :
    Achieves r bs (tok :: bs) (Elaboration.statement (.bind tok ann e) cap (fun xs _ => visit xs)) := by
  have arg := reads (cover.input (e := e) (by simp [inputs]))
  have own := cover.decl (t := tok) (by simp [declarations])
  unfold Elaboration.statement
  introduce_binding own

theorem owner (cover : Covers r bs (.usingOwner policy tok e)) :
    Achieves r bs (tok :: bs) (Elaboration.statement (.usingOwner policy tok e) cap (fun xs _ => visit xs)) := by
  have arg := reads (cover.input (e := e) (by simp [inputs]))
  have own := cover.decl (t := tok) (by simp [declarations])
  unfold Elaboration.statement
  introduce_binding own

theorem capture (cover : Covers r bs (.capture tok e)) :
    Achieves r bs (tok :: bs) (Elaboration.statement (.capture tok e) cap (fun xs _ => visit xs)) := by
  have arg := capture_ok (cover.input (e := e) (by simp [inputs]))
  have own := cover.decl (t := tok) (by simp [declarations])
  unfold Elaboration.statement
  introduce_binding own

theorem destruct (cover : Covers r bs (.unpack tok names e)) :
    Achieves r bs (extended bs names) (Elaboration.statement (.unpack tok names e) cap (fun xs _ => visit xs)) := by
  have rhs := reads (cover.input (e := e) (by simp [inputs]))
  have names_ := cover.unpack
  unfold Elaboration.statement
  apply incoming (rhs _)
  intro val
  apply incoming (known_ok ..)
  intro ty
  apply incoming Relates.get
  intro state
  by_cases valid : state.env.isRecord ty
  · by_cases len : (state.env.fields ty).size = names.size
    · simp only [valid,len,↓reduceIte,bne_self_eq_false,Bool.false_eq_true,pure_bind]
      exact outgoing (field_bindings names_ len) (fun _ => Relates.pure _)
    · simp [valid,len]
      exact reject
  · simp [valid]
    exact reject

theorem pattern_bind (cover : Covers r bs (.patternBind tag names e fail)) (ih : Smaller r (.patternBind tag names e fail) visit) :
    Achieves r bs (extended bs names) (Elaboration.statement (.patternBind tag names e fail) cap (fun xs _ => visit xs)) := by
  have rhs := outcome_ok (cover.input (e := e) (by simp [inputs]))
  have other := failure_body cover ih
  have names_ := cover.pattern
  unfold Elaboration.statement
  repeat' first
    | (solve | with_reducible apply outgoing (pattern names_); intro _;keeps_origins)
    | next_binding

end ViveProofs.Inference.Origins
