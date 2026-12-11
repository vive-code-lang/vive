-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Refresh
import ViveProofs.Diagnostics.Editor.Position.Map

/-! How each successfully processed notification changes the open source snapshot. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Lean (Json fromJson?)
open Lean.Lsp (DidOpenTextDocumentParams DidChangeTextDocumentParams DidCloseTextDocumentParams)
open Vive.Surface.ModuleGraph (overlayPath)

inductive Action where
  | set (key uri : String) (version : Nat) (text : String)
  | close (key : String)
  | keep

def Action.apply (a : Action) (before : String → Option Buffer) (key : String) : Option Buffer :=
  match a with
  | .set k uri version text => if k = key then some ⟨uri,version,Document.parse k text⟩ else before key
  | .close k => if k = key then none else before key
  | .keep => before key

def opening (arg : DidOpenTextDocumentParams) (k : String) : Action :=
  .set k arg.textDocument.uri arg.textDocument.version arg.textDocument.text

def revision (arg : DidChangeTextDocumentParams) (f : OpenFile) : Action :=
  .set f.index.doc.path arg.textDocument.uri (arg.textDocument.version?.getD f.version)
    (Document.applyChanges arg.contentChanges f.index.doc.map).source

/-- The buffer action for a successfully processed protocol notification.
    File identity comes from the editor's actual path resolver. -/
inductive Event (s : Server) (p : Json) (u : IO.RealWorld) : String → Action → Prop
  | opened (arg : DidOpenTextDocumentParams) (decode : fromJson? p = .ok arg)
      (file : _root_.System.Uri.fileUriToPath? arg.textDocument.uri = some path)
      (key : Returned (overlayPath path) u k t) : Event s p u "textDocument/didOpen" (opening arg k.toString)
  | ignored (arg : DidOpenTextDocumentParams) (decode : fromJson? p = .ok arg)
      (other : _root_.System.Uri.fileUriToPath? arg.textDocument.uri = none) : Event s p u "textDocument/didOpen" .keep
  | changed (arg : DidChangeTextDocumentParams) (decode : fromJson? p = .ok arg)
      (found : s.findDoc arg.textDocument.uri = .ok f) : Event s p u "textDocument/didChange" (revision arg f)
  | closed (arg : DidCloseTextDocumentParams) (decode : fromJson? p = .ok arg)
      (found : s.findDoc arg.textDocument.uri = .ok f) : Event s p u "textDocument/didClose" (.close f.index.doc.path)
  | other (h : method ∉ ["textDocument/didOpen","textDocument/didChange","textDocument/didClose"]) : Event s p u method .keep

open Returned

theorem notified {s : Server} (run : Returned (s.notify out method params) u next v) :
    ∃ action, Event s params u method action ∧ current next = action.apply (current s) := by
  unfold Server.notify at run
  split at run
  · obtain ⟨arg,decode,run⟩ := before.mp run
    dsimp only at run
    cases file : _root_.System.Uri.fileUriToPath? arg.textDocument.uri <;> rw [file] at run
    case some path =>
      obtain ⟨k,_,lookup,run⟩ := then_.mp run
      refine ⟨_,.opened arg decode file lookup,?_⟩
      rw [refreshed run]
      funext key
      exact update s
    case none =>
      cases (given.mp run).1
      exact ⟨_,.ignored arg decode file,rfl⟩
  · obtain ⟨arg,decode,run⟩ := before.mp run
    obtain ⟨f,found,run⟩ := before.mp run
    refine ⟨_,.changed arg decode found,?_⟩
    rw [refreshed run]
    funext key
    unfold revision
    rw [←(findDoc found).1,Position.snapshot]
    exact update s
  · obtain ⟨arg,decode,run⟩ := before.mp run
    obtain ⟨f,found,run⟩ := before.mp run
    refine ⟨_,.closed arg decode found,?_⟩
    rw [refreshed run]
    funext key
    exact remove s
  · exact ⟨_,.other (by decide),refreshed run⟩
  · exact ⟨_,.other (by decide),refreshed run⟩
  · cases (given.mp run).1
    exact ⟨_,.other (by simp_all),rfl⟩


private theorem agree (l : Event s params u m left) (r : Event s params u n right) (same : m = n) : left = right := by
  cases l <;> cases r <;> simp_all [Returned]

theorem Event.applied (event : Event s params u method a) (run : Returned (s.notify out method params) u next v) :
    current next = a.apply (current s) := by
  obtain ⟨b,actual,eq⟩ := notified run
  rwa [agree actual event rfl] at eq

end State

end ViveProofs.Diagnostics.Editor
