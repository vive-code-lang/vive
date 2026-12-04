-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BufferOps
import ViveProofs.CoreSyntax.StorageOp.Args

/-! A writable buffer has an owned descriptor. Reads accept either
    that descriptor or a reference to it. A slice supplied to a
    buffer operation must carry the same element type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer
open Vive.Core (Ty Result Op)
open Vive.Core.Check (OperandScope bufferElem bufferSlot)
open Header (bind_iff)
open SystemOp (Typed)

abbrev Target (s : OperandScope) := Owned s Ty.buf
abbrev Input (s : OperandScope) := Readable s Ty.buf

def Pair (s : OperandScope) (a b : String) (t : Ty → Ty) (i j : Nat) :=
  ∃ e, Typed s a (.buf e) i ∧ Typed s b (t e) j

theorem elem_iff : bufferElem s i = .ok t ↔ (s.slot i).ty = .buf t := by
  unfold bufferElem; dsimp only
  split <;> simp_all [pure,Except.pure,throw]

theorem slot_iff : bufferSlot s n = .ok i ↔ Target s n i := by
  simp only [bufferSlot,bind_iff,elem_iff,pure,Except.pure,Except.ok.injEq]
  exact ⟨fun ⟨_,m,t,e,rfl⟩ => ⟨t,m,e⟩,fun ⟨t,m,e⟩ => ⟨_,m,t,e,rfl⟩⟩

theorem accessible (s : OperandScope) (n : String) (i : Nat) (t : Ty) :
    (do
      let src ← s.index n
      match (s.slot src).ty with
      | .buf elem | .ref (.buf elem) => pure (src,elem)
      | _ => throw s!"'{n}' is not a buffer or a reference to one") = .ok (i,t) ↔ Readable s Ty.buf n i t := by
  constructor
  · intro h
    obtain ⟨i,name,more⟩ := bind_iff.mp h
    split at more
    · rename_i t shape; cases more; exact .inl ⟨name,shape⟩
    · rename_i t shape; cases more; exact .inr ⟨name,shape⟩
    · cases more
  · rintro (⟨name,shape⟩|⟨name,shape⟩) <;> exact bind_iff.mpr ⟨_,name,by rw [shape];rfl⟩

theorem slice_iff (s : OperandScope) (a b msg : String) :
    (do
      let buf ← bufferSlot s a
      let src ← s.index b
      unless (s.slot src).ty == Ty.slice (← bufferElem s buf) do throw msg
      return (buf,src)) = .ok x ↔ Pair s a b Ty.slice x.1 x.2 := by
  constructor
  · intro h
    obtain ⟨i,buf,h⟩ := bind_iff.mp h
    obtain ⟨j,src,h⟩ := bind_iff.mp h
    obtain ⟨t,found,h⟩ := bind_iff.mp h
    obtain ⟨_,place,_⟩ := slot_iff.mp buf
    split at h
    · rename_i ty
      cases h
      exact ⟨_,⟨place,elem_iff.mp found⟩,src,eq_of_beq ty⟩
    · cases h
  · rintro ⟨e,buf,src,ty⟩
    refine bind_iff.mpr ⟨_,slot_iff.mpr ⟨e,buf⟩,bind_iff.mpr ⟨_,src,bind_iff.mpr ⟨e,elem_iff.mpr buf.2,?_⟩⟩⟩
    simp [ty,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Buffer
