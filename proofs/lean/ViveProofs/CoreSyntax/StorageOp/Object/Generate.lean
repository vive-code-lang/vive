-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.FieldLookup.Proof
import ViveProofs.CoreSyntax.StorageOp.Object.Walk
import ViveProofs.CoreSyntax.StorageOp.Object.Derive
import ViveProofs.CoreSyntax.StorageOp.Object.Labels

/-! The named path and layout path together completely
    characterize the production projection descriptor. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (selectWindow describes)
open Header (bind_iff)

private theorem start (names : ObjectCodec.Names rs t labels ids leaf)
    (ok : describes rs parent t) (pos : ObjectCodec.Path parent ids child shift)
    (advances : Advances rs step) :
    forIn labels (⟨0,parent,t⟩ : Cursor) step = .ok ⟨shift,child,leaf⟩ := by
  simpa only [Nat.zero_add] using (through names ok pos).2 _ advances 0

private theorem distinct (n : Nat) (t : Ty) : Ty.array n t ≠ t := by
  intro h
  have e := congrArg sizeOf h
  simp at e

theorem generate (h : Selection rs t goal labels p) : selectWindow rs t goal labels = .ok p := by
  rcases p with ⟨path,parent,offset,n,l⟩
  obtain ⟨eq,fit,ready,ids,leaf,child,elem,names,pos,made,geom,amount⟩ := h
  dsimp only at eq ready pos geom amount
  subst path
  subst l
  change offset + n * elem.layout.size ≤ parent.layout.size at fit
  unfold selectWindow
  refine bind_iff.mpr ⟨parent,ObjectCodec.generated ready,bind_iff.mpr ⟨(⟨offset,child,leaf⟩ : Cursor),?_,?_⟩⟩
  · refine start names ready pos ?_
    intro name args r label i a off fs found index
    simp [found,Record.fieldType?_eq,index,bind,Except.bind,pure,Except.pure]
  · have val := ObjectCodec.generated made
    cases goal with
    | none =>
      obtain ⟨plain,rfl⟩ := amount
      simp only [Option.getD] at val
      simp [plain,val,fit,bind,Except.bind,pure,Except.pure]
    | some t =>
      simp only [Option.getD] at val
      rcases amount with ⟨rfl,rfl⟩ | rfl
      · simp only [Nat.one_mul] at fit
        simp [val,fit,bind,Except.bind,pure,Except.pure]
      · simp [val,fit,distinct,bind,Except.bind,pure,Except.pure]

theorem select_iff : selectWindow rs outer target labels = .ok p ↔ Selection rs outer target labels p :=
  ⟨derive,generate⟩

end ViveProofs.CoreSyntax.StorageOp.Object
