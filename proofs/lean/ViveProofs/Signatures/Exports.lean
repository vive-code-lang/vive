-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Signature
import Std.Data.HashMap.Lemmas

namespace ViveProofs.Signatures
open Vive.Surface.Package

/-- Enumeration preserves each public alias and its defining symbol,
    including when several aliases refer to the same definition. -/
theorem exported_iff (e : ExportedName) :
    e ∈ exportedNames pkg modules table ↔
      e.source ∈ modules ∧ e.source.package = pkg ∧ (table e.source)[e.localName]? = some e.symbol := by
  simp only [exportedNames,List.mem_flatMap,List.mem_filter,beq_iff_eq,List.mem_map]
  constructor
  · rintro ⟨m,⟨known,own⟩,⟨n,s⟩,hit,rfl⟩
    exact ⟨known,own,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit⟩
  · rintro ⟨known,own,hit⟩
    exact ⟨e.source,⟨known,own⟩,⟨e.localName,e.symbol⟩,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩

end ViveProofs.Signatures
