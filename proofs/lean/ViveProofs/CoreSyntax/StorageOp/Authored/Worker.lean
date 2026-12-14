-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Reader
import ViveProofs.CoreSyntax.Linked.Visibility

/-! The argument list of a source worker combines written formals
    and instances of frame schema fields. The completed body may
    contain additional result slots and private control labels. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core

theorem original (h : Schemas.Groups.Generated n) : Original n := by
  rcases h with name | ⟨fr,k,_,_,rfl⟩
  · exact .inl name
  · right; reserved_word "(private"

theorem hidden (h : Schemas.Groups.Generated n) : Visible n := (original h).visible

theorem declaredBody (w : Linked.Worker v m d p) : Locals p ∧ Labels p := by
  obtain ⟨_,h,sig,read⟩ := w.typed
  have empty : h.locals = [] := congrArg Proc.locals sig.result
  have none_ : h.labels = [] := congrArg Proc.labels sig.result
  apply body v.types _ _ read
  · change SlotNames h.locals
    simp [SlotNames,empty]
  · change Labels h
    simp [Labels,none_]

theorem worker (w : Linked.AuthoredWorker ms v m d p) : Valid p ∧ Labels p := by
  obtain ⟨locals,labels⟩ := declaredBody w.toWorker
  exact ⟨Valid.make (fun _ mem => (original (w.argumentName mem)).imp_left .inl) locals,labels⟩

theorem named (w : Linked.AuthoredWorker ms v m d p) (source : Words ws) : NamesOn (.ofProc p) ws :=
  ((worker w).1.entries source).scope p

end ViveProofs.CoreSyntax.StorageOp.Authored
