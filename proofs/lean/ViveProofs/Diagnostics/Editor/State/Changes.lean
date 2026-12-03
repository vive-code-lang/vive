-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Changes
import ViveProofs.Diagnostics.Editor.Broadcast.Delivery
import ViveProofs.Diagnostics.Editor.State.Responses

/-! The exact input scalars validated by a versioned edit and committed by a client revision. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Lean (fromJson? toJson)
open Lean.Lsp (DidChangeTextDocumentParams)
open ViveProofs.Text.LineEndings (normalize)

theorem Session.map (t : Session out s) (read : s.findDoc uri = .ok f) :
    f.index.doc.map = Document.fileMap f.index.doc.map.source := by
  have eq := t.opened (t.selected read).2.1
  exact (congrArg Document.map eq).trans (Position.doc ..).2

def revised (arg : DidChangeTextDocumentParams) (f : OpenFile) := Position.changed f.index.doc.map.source arg.contentChanges

theorem revision_exact (t : Session out s) (arg : DidChangeTextDocumentParams) (read : s.findDoc arg.textDocument.uri = .ok f) :
    revision arg f = .set f.index.doc.path arg.textDocument.uri (arg.textDocument.version?.getD f.version) (revised arg f) := by
  unfold revision
  rw [t.map read,Position.changes_exact]
  rfl

/-- From the input message to the actual committed document, selected
    client version and diagnostic notification. The independent
    scalar edit semantics includes every possible UTF-16 endpoint. -/
theorem changed (t : Session out s) (run : Returned (s.notify out "textDocument/didChange" params) u next v) :
    ∃ (arg : DidChangeTextDocumentParams) (f g : OpenFile), fromJson? params = .ok arg ∧ s.findDoc arg.textDocument.uri = .ok f ∧
      next.docs[f.index.doc.path]? = some g ∧ g.uri = arg.textDocument.uri ∧ g.version = arg.textDocument.version?.getD f.version ∧
      g.index.doc = Document.parse f.index.doc.path (revised arg f) ∧ Broadcast.emitted next out g.uri ∧
      (Unique next g → (Broadcast.notification next g.uri).param.getObjVal? "version" = .ok (toJson g.version)) := by
  have h := run
  simp only [Server.notify] at h
  obtain ⟨arg,decode,h⟩ := Returned.before.mp h
  obtain ⟨f,select,_⟩ := Returned.before.mp h
  have ev := Event.changed (u := u) arg decode select
  rw [revision_exact t arg select] at ev
  obtain ⟨g,hit,eq,posted,ver⟩ := Broadcast.revision ev run
  have uri : g.uri = arg.textDocument.uri := congrArg Buffer.uri eq
  have version : g.version = arg.textDocument.version?.getD f.version := congrArg Buffer.version eq
  refine ⟨arg,f,g,decode,select,hit,uri,version,congrArg Buffer.document eq,?_,?_⟩
  · rwa [uri]
  · intro unique
    rw [uri,version]
    exact ver unique

def replacement (p : Proposal s params) := String.mk (Position.change p.doc.map.source.toList (.rangeChange p.range p.text))

theorem proposed (t : Session out s) (p : Proposal s params) : p.proposed = replacement p := by
  unfold Proposal.proposed Proposal.doc
  rw [t.map p.current.lookup,Position.change_exact]
  rfl

theorem inspected (t : Session out s) {p : Proposal s params} (v : Validated p u w) :
    p.overlay[p.doc.path]? = some (replacement p) ∧ v.index.doc = Document.parse p.doc.path (replacement p) := by
  rw [←proposed t p]
  exact ⟨p.target,State.validation v.validated⟩

theorem splice (t : Session out s) (p : Proposal s params) (split_ : p.doc.map.source.toList = front ++ body ++ rest)
    (area : p.range = Position.segment front body) : p.proposed.toList = front ++ normalize p.text.toList ++ rest := by
  rw [proposed t p,replacement,area,split_,Position.replacement]
  rfl


end State

end ViveProofs.Diagnostics.Editor
