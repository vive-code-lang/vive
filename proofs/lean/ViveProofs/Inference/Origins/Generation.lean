-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Statement
import ViveProofs.Inference.Origins.Formals
import ViveProofs.Inference.Persistence.Rows
import ViveProofs.Effects.Generation.Rows

/-! Origin entries from actual function generation and their retention through emission. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open scoped ViveProofs.Effects.Generation
open Persistence (signature)

def bodyScope (ps : List Token) (f : FunctionDecl) := match f.body with
  | .statements xs => visibleAfter ps.reverse xs.toList
  | _ => ps.reverse

private theorem check_body (w : Work) (ps : List Token) :
    Achieves (Source ps w.function) ps.reverse (bodyScope ps w.function) w.checkBody := by
  unfold Work.checkBody bodyScope
  cases shape : w.function.body
  case statements body =>
    have refs : Whole (Source ps w.function) ps.reverse body.toList := fun _ _ link => .body shape link
    apply outgoing (statements body _ refs)
    intro _
    keeps_origins
  all_goals keeps_origins

/-- A body's emitted origins are either formals of its actual input
    signature or lexical binding edges of its own statements. -/
theorem generated {w : Work} (ok : Reads (w.generate sig result) q row z) :
    accounted (Source (names sig) w.function) row.origins := by
  unfold Work.generate at ok
  obtain ⟨_,start,init,ok⟩ := (reads_bind ..).mp ok
  have source : Agrees (Source (names sig) w.function) [] start := by cases init; exact cleared _ rfl rfl
  obtain ⟨_,mid,params,ok⟩ := (reads_bind ..).mp ok
  have before_ := (arguments sig w.function).success params source
  obtain ⟨_,after_,body,ok⟩ := (reads_bind ..).mp ok
  have final_ := (check_body w (names sig)).success body before_
  cases ok
  exact final_.sources

theorem inferred (ok : Reads (infer w) q row z) : accounted (Source (names (signature q w)) w.function) row.origins := by
  obtain ⟨_,_,_,body⟩ := Persistence.infer_entry ok
  exact generated body

theorem finished (ok : Reads (Elaboration.finish row) q f z) : f.origins = row.origins := by
  unfold Elaboration.finish at ok
  repeat' first
    | (rw [ViveProofs.Parser.reads_pure] at ok; rw [←ok.1])
    | (rw [reads_bind] at ok; obtain ⟨_,_,_,ok⟩ := ok)
    | split at ok

end ViveProofs.Inference.Origins
