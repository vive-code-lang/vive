-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Edit

/-! Recover the exact versioned document and edit from the workspace-edit payload. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor
open Lean (toJson Json)
open Lean.Lsp (VersionedTextDocumentIdentifier Range)

private theorem two (a b : String) (v w : Json) (diff : a ≠ b) :
    (Json.mkObj [(a,v),(b,w)]).getObjVal? a = .ok v ∧ (Json.mkObj [(a,v),(b,w)]).getObjVal? b = .ok w := by
  have unique : ([(a,v),(b,w)].map Prod.fst).Nodup := by simp [diff]
  simp [Wire.Object.field unique]

private theorem identifier (arg : VersionedTextDocumentIdentifier) (uri : arg.uri = path) (num : arg.version? = some n) :
    toJson arg = Json.mkObj [("uri",toJson path),("version",toJson n)] := by
  cases arg; cases uri; cases num
  rfl

/-- Fields a client can recover from the JSON value itself. Each array
    contains exactly one object and the edit refers to the current
    buffer, body range, and replacement text from the request. -/
structure Replacement (p : Proposal s params) (reply : Json) : Prop where
  changes : reply.getObjVal? "documentChanges" = .ok (.arr #[p.change])
  document : p.change.getObjVal? "textDocument" = .ok (toJson p.arg)
  file : (toJson p.arg).getObjVal? "uri" = .ok (toJson p.file.uri)
  version : (toJson p.arg).getObjVal? "version" = .ok (toJson p.file.version)
  edits : p.change.getObjVal? "edits" = .ok (.arr #[toJson p.edit])
  span : (toJson p.edit).getObjVal? "range" = .ok (toJson p.range)
  text : (toJson p.edit).getObjVal? "newText" = .ok (toJson p.text)

theorem Proposal.fields (p : Proposal s params) : Replacement p p.reply := by
  have who := identifier p.arg p.current.opened.1 p.current.revision
  have file : (toJson p.arg).getObjVal? "uri" = .ok (toJson p.file.uri) ∧
      (toJson p.arg).getObjVal? "version" = .ok (toJson p.file.version) := by
    rw [who]
    exact two _ _ _ _ (by decide)
  have change : p.change.getObjVal? "textDocument" = .ok (toJson p.arg) ∧
      p.change.getObjVal? "edits" = .ok (.arr #[toJson p.edit]) := two _ _ _ _ (by decide)
  have edit : (toJson p.edit).getObjVal? "range" = .ok (toJson p.range) ∧
      (toJson p.edit).getObjVal? "newText" = .ok (toJson p.text) := two _ _ _ _ (by decide)
  refine ⟨?_,change.1,file.1,file.2,change.2,edit.1,edit.2⟩
  unfold Proposal.reply
  rw [Wire.Object.field (by simp)]
  exact List.mem_singleton_self _

theorem bodyEdit {s : Server} (run : Returned (s.bodyEdit params) start json stop) :
    ∃ p : Proposal s params, (∀ q : Proposal s params, p = q) ∧ Nonempty (Validated p start stop) ∧ Replacement p json := by
  obtain ⟨p,valid,rfl⟩ := bodyEdit_iff.mp run
  exact ⟨p,p.unique,valid,p.fields⟩

end ViveProofs.Diagnostics.Editor
