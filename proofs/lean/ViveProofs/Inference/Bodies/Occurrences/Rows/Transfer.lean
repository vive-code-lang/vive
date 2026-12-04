-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Selection
import ViveProofs.Inference.Bodies.Checking.Frontend

/-! Effect admission and loan marking preserve all
    expression, binding and signature types of the
    corresponding source function. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Finalization (visible)
open Effects (SameBodies bodyView)

namespace Rules

theorem Identifies.transfer {f g : CheckedFunction} (eq : bodyView f = bodyView g) (h : Identifies s w f) :
    Identifies s w g := by
  have loc := congrArg Output.location eq
  change Output.location f = Output.location g at loc
  have same := congrArg visible eq
  change visible f = visible g at same
  unfold Identifies
  rw [←loc,←same]
  exact h

theorem Delivered.transfer (h : Delivered s ws a.functions) (eq : SameBodies a b) : Delivered s ws b.functions := by
  have size : a.functions.size = b.functions.size := by simpa using congrArg Array.size eq
  refine ⟨h.1.trans size,?_⟩
  intro i x k
  have v : i < a.functions.size := h.1 ▸ x
  apply (h.2 i x v).transfer
  have take := congrArg (fun xs : Array CheckedFunction => xs[i]?) eq
  simpa [v,k] using take

end Rules

theorem Identifies.transfer {f g : CheckedFunction} (eq : bodyView f = bodyView g) (h : Identifies s ws w f) :
    Identifies s ws w g :=
  Rules.Identifies.transfer (s := ordinary s ws) eq h

theorem Delivered.transfer (h : Delivered s ws a.functions) (eq : SameBodies a b) : Delivered s ws b.functions :=
  Rules.Delivered.transfer (s := ordinary s ws) h eq

end ViveProofs.Inference.Bodies.Occurrences.Rows
