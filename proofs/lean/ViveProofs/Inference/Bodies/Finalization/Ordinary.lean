-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Emit
import ViveProofs.Inference.Bodies.Finalization.Chart

/-! At the first shared closure the ordinary grammar
    has an empty specialization queue. Rebuilding the
    expression map preserves its types and targets. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (Table)
open Persistence (signature)

def normalized (rows : Array Inferred) (ts : Table) (r : Inferred) := instanceRow {rows} ts r

private theorem rebuilt {ts : Table} {r : Inferred} (k : Key) :
    (r.specialize ts {}).exprs[k]? = r.exprs[k]? := by
  have form := ViveProofs.Effects.Generation.Sites.rebuild r.exprs (fun _ v => v) k
  simpa [Inferred.specialize] using form

theorem normalized_sites (rows ts r) (k : Key) : (normalized rows ts r).exprs[k]? = r.exprs[k]? := by
  unfold normalized instanceRow
  simp only [Std.HashMap.getD_empty]
  exact rebuilt k

theorem normalized_chart (rows ts r) : chart q (normalized rows ts r) = chart q r := by
  funext σ
  refine Chart.ext ?_ rfl rfl rfl
  funext k
  change (normalized rows ts r).exprs[k]?.map _ = r.exprs[k]?.map _
  rw [normalized_sites]

theorem visible_origin (pl : Instances) (f) : visible (origin pl f) = visible f := rfl

end ViveProofs.Inference.Bodies.Finalization
