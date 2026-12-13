-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Physical
import ViveProofs.Diagnostics.Editor.Edit

/-! The production validation route of an open source or a checked replacement. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open Vive.Editor
open _root_.System (FilePath)
open Vive.Surface (ModuleGraph)

local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def projectIndex (s : Server) (doc : Document) := s.project.bind (·.index? doc)
inductive Route (s : Server) (doc : Document) (tab : Table) (u v : IO.RealWorld) (idx : Index) : Prop
  | project (loaded : projectIndex s doc = some idx)
  | core (standalone : projectIndex s doc = none) (accepted : Accepted doc tab s.provider.library?)

theorem validate (run : Returned (Vive.Editor.validate doc tab s) u idx v) (ok : idx.error = none) : Route s doc tab u v idx := by
  unfold Vive.Editor.validate at run
  simp only [bind_pure,pure_bind] at run
  rcases caught run with run | ⟨err,w,fail⟩
  · cases loaded : projectIndex s doc with
    | some i =>
      unfold projectIndex at loaded
      rw [loaded] at run
      cases (given.mp run).1
      exact .project loaded
    | none =>
      unfold projectIndex at loaded
      simp only [loaded] at run
      obtain ⟨accepted⟩ := physical run ok
      exact .core loaded accepted
  · cases (given.mp fail).1
    contradiction

theorem Route.physical (r : Route s doc tab u v idx) (open_ : projectIndex s doc = none) :
    Nonempty (Accepted doc tab s.provider.library?) := by
  cases r with
  | project mine => rw [open_] at mine; contradiction
  | core _ accepted => exact ⟨accepted⟩

def draft (p : Proposal s params) := Document.parse p.doc.path p.proposed

theorem proposal {p : Proposal s params} (v : Validated p initial stop) :
    Route {s with project := v.project} (draft p) p.overlay v.middle stop v.index :=
  validate v.validated v.admitted

theorem proposed_text (p : Proposal s params) (captured : Accepted (draft p) p.overlay library?)
    (included : (p.doc.path,text) ∈ captured.files.texts) : text = p.proposed :=
  captured.ready.consistent _ included _ p.target

theorem imported_buffer (p : Proposal s params) (captured : Accepted (draft p) p.overlay library?)
    (other : p.doc.path ≠ key) (opened : s.docs[key]? = some f) (included : (key,text) ∈ captured.files.texts) :
    text = f.index.doc.map.source :=
  captured.ready.consistent _ included _ ((p.others other).trans (Buffers.active opened))

end Capture

end ViveProofs.Diagnostics.Editor
