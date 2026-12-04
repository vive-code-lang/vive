-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SparseOps
import ViveProofs.CoreSyntax.StorageOp.Args

/-! Indexed storage permits reads through a shared reference.
    Mutation selects the owned descriptor and its element type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core (Ty Result Op)
open Vive.Core.Check (OperandScope slotsElem)
open Header (bind_iff)
open SystemOp (Typed)

abbrev Target (s : OperandScope) := Owned s Ty.slots
abbrev Input (s : OperandScope) := Readable s Ty.slots

def Pair (s : OperandScope) (a b : String) (t : Ty → Ty) (i j : Nat) :=
  ∃ e, Typed s a (.slots e) i ∧ Typed s b (t e) j

theorem elem_iff : slotsElem s i = .ok t ↔ (s.slot i).ty = .slots t := by
  unfold slotsElem; dsimp only
  split <;> simp_all [pure,Except.pure,throw]

theorem slot_iff (s : OperandScope) (n : String) (i : Nat) :
    (do let k ← s.index n; let _ ← slotsElem s k; pure k) = .ok i ↔ Target s n i := by
  simp only [bind_iff,elem_iff,pure,Except.pure,Except.ok.injEq]
  exact ⟨fun ⟨_,m,t,e,rfl⟩ => ⟨t,m,e⟩,fun ⟨t,m,e⟩ => ⟨_,m,t,e,rfl⟩⟩

theorem accessible (s : OperandScope) (n : String) (i : Nat) (t : Ty) :
    (do
      let src ← s.index n
      match (s.slot src).ty with
      | .slots elem | .ref (.slots elem) => pure (src,elem)
      | _ => throw s!"'{n}' is not indexed storage or a reference to it") = .ok (i,t) ↔ Readable s Ty.slots n i t := by
  constructor
  · intro h
    obtain ⟨i,name,more⟩ := bind_iff.mp h
    split at more
    · rename_i t shape; cases more; exact .inl ⟨name,shape⟩
    · rename_i t shape; cases more; exact .inr ⟨name,shape⟩
    · cases more
  · rintro (⟨name,shape⟩|⟨name,shape⟩) <;> exact bind_iff.mpr ⟨_,name,by rw [shape];rfl⟩

end ViveProofs.CoreSyntax.StorageOp.Sparse
