-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Execution
import ViveProofs.Diagnostics.Editor.Open

/-! The versioned request must identify the exact currently open document and revision. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor
open Lean (Json toJson)
open Lean.Lsp (VersionedTextDocumentIdentifier)
open Returned

def requested (params : Json) := params.getObjValAs? VersionedTextDocumentIdentifier "textDocument"

structure Current (s : Server) (params : Json) (arg : VersionedTextDocumentIdentifier) (f : OpenFile) : Prop where
  request : requested params = .ok arg
  lookup : s.findDoc arg.uri = .ok f
  revision : arg.version? = some f.version

theorem Current.opened (h : Current s params arg f) : arg.uri = f.uri ∧ ∃ path : String, s.docs[path]? = some f :=
  ⟨(findDoc h.lookup).1.symm,(findDoc h.lookup).2⟩

theorem Current.accepted (h : Current s params arg f) : s.versioned params = pure (arg,f) := by
  obtain ⟨id_,doc,revision⟩ := h
  unfold requested at id_
  simp [Server.versioned,id_,doc,revision,IO.ofExcept]

theorem versioned_iff {s : Server} :
    Returned (s.versioned params) start (arg,f) stop ↔ Current s params arg f ∧ start = stop := by
  constructor
  · intro run
    obtain ⟨key,req,run⟩ := before.mp run
    obtain ⟨doc,found,run⟩ := before.mp run
    split at run
    · rename_i valid
      obtain ⟨eq,same⟩ := given.mp run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨req,found,by simpa using valid⟩,same⟩
    · contradiction
  · rintro ⟨h,rfl⟩
    rw [h.accepted]; rfl

theorem stale {s : Server} (key : requested params = .ok arg) (found : s.findDoc arg.uri = .ok f)
    (changed : arg.version? ≠ some f.version) :
    s.versioned params = throw (IO.userError "source version changed") := by
  unfold requested at key
  simp [Server.versioned,key,found,changed,IO.ofExcept]

theorem stale_edit {s : Server} (key : requested params = .ok arg) (found : s.findDoc arg.uri = .ok f)
    (changed : arg.version? ≠ some f.version) :
    s.bodyEdit params = throw (IO.userError "source version changed") := by
  unfold Server.bodyEdit
  rw [stale key found changed]
  rfl

end ViveProofs.Diagnostics.Editor
