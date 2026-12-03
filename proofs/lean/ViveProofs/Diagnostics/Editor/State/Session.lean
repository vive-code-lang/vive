-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Event
import ViveProofs.Diagnostics.Editor.Position.Displayed

/-! Documents selected during an editor session are parsed from the live text under their own keys. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

def Coherent (docs : String → Option Buffer) := ∀ k b, docs k = some b →
  b.document = Document.parse k b.document.map.source

theorem Action.coherent (a : Action) (prev : Coherent docs) : Coherent (a.apply docs) := by
  intro k b hit
  cases a with
  | keep => exact prev k b hit
  | close key =>
    simp only [Action.apply] at hit
    split at hit
    · contradiction
    · exact prev k b hit
  | set key uri version text =>
    simp only [Action.apply] at hit
    split at hit
    · subst key; cases Option.some.inj hit; simp only [Position.source]
    · exact prev k b hit

def fresh (provider : Option _root_.System.FilePath) (project : Option Project) : Server := {provider,project}

/-- Open snapshots reachable from a fresh server by any finite number
    of successful notifications. IO between notifications is arbitrary. -/
inductive Session (out : IO.FS.Stream) : Server → Prop
  | start : Session out (fresh provider project)
  | after (prev : Session out s) (run : Returned (s.notify out method params) u next v) : Session out next

theorem Session.coherent (trace : Session out s) : Coherent (current s) := by
  induction trace with
  | start => intro k b hit; simp [current,fresh] at hit
  | after _ run ih =>
    obtain ⟨a,_,eq⟩ := notified run
    rw [eq]
    exact a.coherent ih

theorem Session.opened (trace : Session out s) (live : s.docs[key]? = some f) :
    f.index.doc = Document.parse key f.index.doc.map.source := trace.coherent _ _ (active live)

theorem Session.key {path : String} {f : OpenFile} (trace : Session out s) (live : s.docs[path]? = some f) : f.index.doc.path = path := by
  rw [trace.opened live,(Position.doc ..).1]

theorem Session.selected (trace : Session out s) (hit : s.findDoc uri = .ok f) :
    f.uri = uri ∧ s.docs[f.index.doc.path]? = some f ∧ s.texts[f.index.doc.path]? = some f.index.doc.map.source := by
  obtain ⟨same,k,active⟩ := findDoc hit
  rw [trace.key active]
  exact ⟨same,active,Buffers.active active⟩

open Vive.Surface.Frame.LocatedMessage (render)

theorem Session.displayed (trace : Session out srv) {idx : Index}
    (known : file ∈ paths idx srv) (longest : Maximal (paths idx srv) (render (some file) n addr why) file)
    (active : srv.docs[idx.pathFor (Problem.atAddress file n addr why)]? = some doc_) (positive : 0 < n) :
    ∃ json r, Published idx srv (Problem.atAddress file n addr why) (render (some file) n addr why) doc_ json ∧
      Payload doc_.index.doc (Problem.atAddress file n addr why) r json ∧
      Position.Region (idx.pathFor (Problem.atAddress file n addr why)) doc_.index.doc.map.source
        (Problem.atAddress file n addr why) r :=
  Position.displayed known longest active (trace.opened active) positive


end State

end ViveProofs.Diagnostics.Editor
