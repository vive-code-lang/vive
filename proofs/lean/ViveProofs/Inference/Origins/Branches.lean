-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Nested

/-! Control-flow branches and loops restore the enclosing lexical bindings. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

variable {visit : Visit}

theorem condition (h : Covers r bs (.branch e yes no)) (ih : Smaller r (.branch e yes no) visit) :
    Checks r bs (Elaboration.statement (.branch e yes no) cap (fun xs _ => visit xs)) := by
  unfold Elaboration.statement
  repeat' first | with_reducible apply branches_ok | source_step h
  exact branch_body h ih (by assumption)

theorem repeated (h : Covers r bs (.loop e body)) (ih : Smaller r (.loop e body) visit) :
    Checks r bs (Elaboration.statement (.loop e body) cap (fun xs _ => visit xs)) := by
  have checked := loop_body h ih
  unfold Elaboration.statement
  source_pass h

theorem counted (h : Covers r bs (.count t e body)) (ih : Smaller r (.count t e body) visit) :
    Checks r bs (Elaboration.statement (.count t e body) cap (fun xs _ => visit xs)) := by
  unfold Elaboration.statement
  source_pass h
  all_goals exact count_body h ih

theorem matched (h : Covers r bs (.matchValue kw e arms)) (ih : Smaller r (.matchValue kw e arms) visit) :
    Checks r bs (Elaboration.statement (.matchValue kw e arms) cap (fun xs _ => visit xs)) := by
  unfold Elaboration.statement
  repeat' first | with_reducible apply branches_ok | source_step h
  rename_i ty _ arm
  exact match_body (ty := ty) h ih arm

end ViveProofs.Inference.Origins
