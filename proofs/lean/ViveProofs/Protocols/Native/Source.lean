-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Callable
import ViveProofs.Exports.Emission

/-! The public exporter selects a rooted graph and includes the protected
    worker call as a complete definition of its emitted translation unit. -/
namespace ViveProofs.Protocols.Native

open Vive.Core
open Vive.Core.Native

open Diagnostics.Debug.Definition (Includes joined)

theorem Enclosed.context (h : Enclosed worker code) (found : Includes code whole) : Enclosed worker whole := by
  obtain ⟨d,v,r,form,part⟩ := h
  exact ⟨d,v,r,form,part.trans found⟩

theorem definition_in_unit (unit : Vive.C.TranslationUnit) (found : code ∈ unit.definitions) : Includes code unit.render :=
  (joined (List.mem_append_right _ found) _).after "\n"

/-- The ordinary, struct, copied-owner, workspace and borrowed entry
    conventions all target the selected worker under the protected plan.
    The selection comes from the same source and root as the public export. -/
theorem selected {s : Surface.Selected input src catalog root} {r : Exports.Request}
    (emitted : r.emit input root = .ok product) (needs : Mask.required s.graph) :
    ∃ entry q, Exports.Emission r input s.graph root entry product ∧ Native.lookupProc s.graph root = .ok q ∧
      Enclosed (entry.lowering.toModule.symbol q.decl.name) product.code := by
  obtain ⟨entry,h⟩ := Exports.selected (s := s) emitted
  obtain ⟨q,found,enclosed⟩ := callable_issued h.prepared needs
  exact ⟨entry,q,h,found,enclosed.context (definition_in_unit _ h.wrapper)⟩

end ViveProofs.Protocols.Native
