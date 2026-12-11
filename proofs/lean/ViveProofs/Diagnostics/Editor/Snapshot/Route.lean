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
def framed (doc : Document) := isSurface doc.map.source || Vive.Surface.Frame.explicitModule doc.map.source
def modules (doc : Document) (tab : Table) := ModuleGraph.load doc.path (some doc.map.source) tab

inductive Route (s : Server) (doc : Document) (tab : Table) (u v : IO.RealWorld) (idx : Index) : Prop
  | project (loaded : projectIndex s doc = some idx)
  | core (standalone : projectIndex s doc = none) (source : framed doc = false)
      (accepted : Accepted doc tab)
  | mixed (standalone : projectIndex s doc = none) (source : framed doc)
      (read : Returned (modules doc tab) u graph t) (mixed : ¬graph.frames.isEmpty)
      (accepted : Accepted doc tab)
  | scalar (standalone : projectIndex s doc = none) (source : framed doc)
      (read : Returned (modules doc tab) u graph t) (scalar : graph.frames.isEmpty)
      (admit : Returned (Vive.Surface.Program.ofGraph graph {providers := s.provider.toList}) t program v)

private theorem scalar (run : Returned (Vive.Editor.surface doc graph provider) u idx v) (ok : idx.error = none) :
    ∃ p, Returned (Vive.Surface.Program.ofGraph graph {providers := provider.toList}) u p v := by
  unfold Vive.Editor.surface at run
  simp only [bind_pure,pure_bind] at run
  rcases caught run with run | ⟨err,w,fail⟩
  · obtain ⟨p,t,read,done⟩ := then_.mp run
    cases (given.mp done).2
    exact ⟨_,read⟩
  · cases (given.mp fail).1
    contradiction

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
      split at run
      · rename_i framed_
        obtain ⟨graph,t,read,run⟩ := then_.mp run
        split at run
        · rename_i plain
          obtain ⟨p,admit⟩ := scalar run ok
          exact .scalar loaded framed_ read plain admit
        · rename_i mixed
          obtain ⟨accepted⟩ := physical run ok
          exact .mixed loaded framed_ read mixed accepted
      · rename_i raw
        obtain ⟨accepted⟩ := physical run ok
        exact .core loaded (Bool.eq_false_iff.mpr raw) accepted
  · cases (given.mp fail).1
    contradiction

theorem Route.physical (r : Route s doc tab u v idx) (open_ : projectIndex s doc = none) (plain : framed doc = false) :
    Nonempty (Accepted doc tab) := by
  cases r with
  | project mine => rw [open_] at mine; contradiction
  | core _ _ accepted => exact ⟨accepted⟩
  | mixed _ has _ _ _ | scalar _ has _ _ _ => rw [plain] at has; contradiction

def draft (p : Proposal s params) := Document.parse p.doc.path p.proposed

theorem proposal {p : Proposal s params} (v : Validated p initial stop) :
    Route {s with project := v.project} (draft p) p.overlay v.middle stop v.index :=
  validate v.validated v.admitted

theorem proposed_text (p : Proposal s params) (captured : Accepted (draft p) p.overlay)
    (included : (p.doc.path,text) ∈ captured.files.texts) : text = p.proposed :=
  captured.ready.consistent _ included _ p.target

theorem imported_buffer (p : Proposal s params) (captured : Accepted (draft p) p.overlay)
    (other : p.doc.path ≠ key) (opened : s.docs[key]? = some f) (included : (key,text) ∈ captured.files.texts) :
    text = f.index.doc.map.source :=
  captured.ready.consistent _ included _ ((p.others other).trans (Buffers.active opened))

end Capture

end ViveProofs.Diagnostics.Editor
