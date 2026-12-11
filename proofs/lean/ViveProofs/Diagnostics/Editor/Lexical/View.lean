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

inductive Admission (s : Server) (d : Document) (tab : Table) (g : ModuleGraph) (mid stop : IO.RealWorld) : Prop
  | mixed (framed_ : ¬g.frames.isEmpty) (physical : Capture.Accepted d tab)
  | scalar (plain : g.frames.isEmpty) (program : Returned (Vive.Surface.Program.ofGraph g {providers := s.provider.toList}) mid p stop)

structure View (s : Server) (doc : Document) (tab : Table) (u v : IO.RealWorld) where
  graph : ModuleGraph
  read : Loaded doc.path (some doc.map.source) tab false none u graph
  middle : IO.RealWorld
  obtained : Returned (Capture.modules doc tab) u graph middle
  admitted : Admission s doc tab graph middle v

theorem view (route : Capture.Route s doc tab u v idx) (local_ : Capture.projectIndex s doc = none)
    (source : Capture.framed doc) : Nonempty (View s doc tab u v) := by
  cases route with
  | project found => rw [local_] at found; contradiction
  | core _ plain => rw [plain] at source; contradiction
  | mixed _ _ read has accepted =>
    obtain ⟨g⟩ := loaded read
    exact ⟨⟨_,g,_,read,.mixed has accepted⟩⟩
  | scalar _ _ read plain ok =>
    obtain ⟨g⟩ := loaded read
    exact ⟨⟨_,g,_,read,.scalar plain ok⟩⟩

theorem document {doc : Document} {s : Server} (run : Returned (Vive.Editor.validate doc s.texts s) u idx v)
    (ok : idx.error = none) (local_ : Capture.projectIndex s doc = none) (source : Capture.framed doc) :
    Nonempty (View s doc s.texts u v) := view (Capture.validate run ok) local_ source

theorem edit {s : Server} {p : Proposal s params} (v : Validated p initial stop)
    (standalone : Capture.projectIndex {s with project := v.project} (Capture.draft p) = none)
    (source : Capture.framed (Capture.draft p)) :
    Nonempty (View {s with project := v.project} (Capture.draft p) p.overlay v.middle stop) :=
  view (Capture.proposal v) standalone source

end Lexical

end ViveProofs.Diagnostics.Editor
