-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Published
import ViveProofs.Diagnostics.Editor.State.Session

/-! The actual client notification after each revision and each removal of a final diagnostic. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

private theorem replacement {s : Server} (run : Returned ((put s k f).refresh out (some k)) u next v) :
    emitted next out f.uri := by
  obtain ⟨r⟩ := round run
  exact r.rechecked (k := k) (by simp [put]) (by simp [affected])

def promised (s : Server) (out : IO.FS.Stream) : Action → Prop
  | .set _ uri _ _ => emitted s out uri
  | _ => True

theorem promises (ev : Event s params u method a) (run : Returned (s.notify out method params) u next v) :
    promised next out a := by
  cases ev with
  | opened arg decode file key =>
    simp only [Server.notify,decode,file,IO.ofExcept,proceed] at run
    obtain ⟨path,_,_,send⟩ := then_.mp run
    let file_ : OpenFile :=
      {uri := arg.textDocument.uri,version := arg.textDocument.version,
       index := {doc := Document.parse path.toString arg.textDocument.text}}
    exact replacement (s := s) (k := path.toString) (f := file_) send
  | @changed f arg decode found =>
    simp only [Server.notify,decode,found,IO.ofExcept,proceed,Position.snapshot] at run
    change emitted next out arg.textDocument.uri
    rw [←(findDoc found).1]
    let text := (Document.applyChanges arg.contentChanges f.index.doc.map).source
    let item : OpenFile :=
      {f with version := arg.textDocument.version?.getD f.version, index := {doc := Document.parse f.index.doc.path text}}
    exact replacement (s := s) (k := f.index.doc.path) (f := item) run
  | ignored _ _ _ | closed _ _ _ | other _ => exact True.intro

open Lean (toJson)

/-- A new buffer revision actually emits a diagnostic notification,
    with its current version when the URI uniquely identifies that file. -/
theorem revision (ev : Event s params u method (.set k uri ver text)) (run : Returned (s.notify out method params) u next v) :
    ∃ f, next.docs[k]? = some f ∧ buffer f = ⟨uri,ver,Document.parse k text⟩ ∧ emitted next out uri ∧
      (Unique next f → (notification next uri).param.getObjVal? "version" = .ok (toJson ver)) := by
  have hit : State.current next k = some ⟨uri,ver,Document.parse k text⟩ := by
    rw [ev.applied run]; simp [Action.apply]
  obtain ⟨f,seen,eq⟩ := Option.map_eq_some'.mp hit
  refine ⟨f,seen,eq,promises ev run,?_⟩
  intro unique
  have addr : f.uri = uri := congrArg Buffer.uri eq
  have num : f.version = ver := congrArg Buffer.version eq
  rw [←addr,←num]
  exact version seen unique

theorem closed {s : Server} (run : Returned (s.notify out "textDocument/didClose" params) u next v)
    (displayed : entries s.published uri ≠ #[]) (none_ : ∀ j, ¬contributed next uri j) :
    emitted next out uri ∧ (notification next uri).param.getObjVal? "diagnostics" = .ok (.arr #[]) := by
  simp only [Server.notify] at run
  obtain ⟨_,_,run⟩ := Returned.before.mp run
  obtain ⟨_,_,run⟩ := Returned.before.mp run
  obtain ⟨r⟩ := round run
  exact r.cleared displayed none_


end Broadcast

end ViveProofs.Diagnostics.Editor
