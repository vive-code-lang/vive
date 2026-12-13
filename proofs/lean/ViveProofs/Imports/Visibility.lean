-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header
import ViveProofs.Imports.Direct

namespace ViveProofs.Imports
open Vive.Source
open Vive.Surface.Frame (CodeGroup)

variable (names : FileNames) (index : Thunk Vive.Surface.Frame.Codes) (only : Bool)

/-- Aliases preserve the tags and fields assigned by their provider. -/
theorem visible_tag {id : String} (active : only = false ∨ !names.own.codes.contains name)
    (binding : names.codes[name]? = some id) (provider : index.get.group? id = some g)
    (h : Codes.Group g raw) :
    Codes.lookup (names.catalog index only) name key = some i ↔ Codes.Has raw key i := by
  have seen := (visible_iff names index only).mpr ⟨active,id,binding,provider⟩
  change Codes.group? (names.catalog index only) name = some g at seen
  simp only [Codes.lookup,seen,Option.bind,h.index.get]
  constructor
  · exact fun entry => ⟨_,h.numbered,entry⟩
  · rintro ⟨_,numbered,entry⟩
    rw [h.numbered.unique numbered]
    exact entry

/-- Linking a provider does not make unselected names visible. -/
theorem inaccessible (missing : names.codes[name]? = none) :
    (names.catalog index only).group? name = none := by
  simp [catalog,missing]

end ViveProofs.Imports
