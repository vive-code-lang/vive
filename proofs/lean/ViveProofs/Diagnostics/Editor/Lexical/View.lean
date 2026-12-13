-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Lexical.Loaded
import ViveProofs.Diagnostics.Editor.Snapshot.Route

/-! A checked lexical edit reads the explicit entry and supplied imports before deriving the admitted program. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open Vive.Surface (ModuleGraph UnitSource)
open Vive.Editor
open _root_.System (FilePath)

/-- An imported unit with an open buffer is parsed from the current
    text of one of its source spellings. Its freshness table has no
    disk original for that path. -/
theorem Loaded.buffer {s : Server} (h : Loaded path input s.texts standalone saved u graph)
    (member : unit ∈ graph.modules) (other : unit.label ≠ basename h.entry)
    (known : ∃ key ∈ aliases h.entry unit.label unit.path, ∃ doc, s.docs[key]? = some doc) :
    (∃ key ∈ aliases h.entry unit.label unit.path, ∃ doc, s.docs[key]? = some doc ∧ unit.source = doc.index.doc.map.source) ∧
      graph.disk[unit.path]? = none := by
  obtain ⟨k,mem,f,hit⟩ := known
  have provided : ∃ name ∈ aliases h.entry unit.label unit.path, ∃ text, s.texts[name]? = some text :=
    ⟨k,mem,_,Buffers.active hit⟩
  refine ⟨?_,h.disk member provided⟩
  obtain ⟨key,alias,read⟩ := h.supplied member (by simp [replacement,other]) provided
  rw [Buffers.texts] at read
  obtain ⟨source,active,eq⟩ := Option.map_eq_some'.mp read
  exact ⟨key,alias,source,active,eq.symm⟩

end Lexical

end ViveProofs.Diagnostics.Editor
