-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Forms
import ViveProofs.CoreSyntax.SystemOp.Scope

/-! Slot selection at typed instruction resolution uses the
    procedure's indexed names and types. A reference destination
    may be local or a parameter with an explicit origin. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core (Ty Proc Arg)
open Vive.Core.Check (OperandScope)
open SystemOp (Typed)

def Local (s : OperandScope) (i : Nat) := s.arguments ≤ i ∨ (s.slot i).origins.isSome

def Loan (s : OperandScope) (n : String) (t : Ty) (i : Nat) := Typed s n t i ∧ Local s i

def Ref (s : OperandScope) (n : String) (elem : Ty) := Loan s n (.ref elem)

private theorem permitted (s : OperandScope) (i : Nat) :
    (decide (i < s.arguments) && (s.slot i).origins.isNone) = false ↔ Local s i := by
  unfold Local; cases (s.slot i).origins <;> simp

theorem loan_iff : (s : OperandScope).loan n t = .ok i ↔ Loan s n t i := by
  unfold OperandScope.loan
  constructor
  · intro h
    obtain ⟨j,loc,more⟩ := Header.bind_iff.mp h
    split at more
    · cases more
    · rename_i ok
      cases more
      exact ⟨SystemOp.typed_iff.mp loc,(permitted ..).mp (Bool.eq_false_iff.mpr ok)⟩
  · rintro ⟨typed,local_⟩
    simp [SystemOp.typed_iff.mpr typed,(permitted ..).mpr local_,bind,Except.bind,pure,Except.pure]

theorem ref_iff : (s : OperandScope).ref n t = .ok i ↔ Ref s n t i := loan_iff

def Owned (s : OperandScope) (kind : Ty → Ty) (n : String) (i : Nat) := ∃ t, Typed s n (kind t) i

def Readable (s : OperandScope) (kind : Ty → Ty) (n : String) (i : Nat) (t : Ty) :=
  Typed s n (kind t) i ∨ Typed s n (.ref (kind t)) i

def Visible (s : OperandScope) (kind : Ty → Ty) (n : String) (i : Nat) := ∃ t, Readable s kind n i t

def Names (s : OperandScope) := ∀ w i, SystemOp.Place s w i → Place w

namespace Names

theorem ofProc (d : Proc) (h : ∀ w ∈ SystemOp.names d, Place w) : Names (.ofProc d) := by
  intro w i m
  obtain ⟨bound,eq,_⟩ := (SystemOp.place_iff d).mp m
  apply h
  rw [←eq]
  exact List.getElem_mem ..

theorem typed (h : Names s) (t : Typed s n ty i) : Place n := h _ _ t.1

theorem owned (h : Names s) (t : Owned s k n i) : Place n := let ⟨_,p⟩ := t; h.typed p

theorem readable (h : Names s) (t : Readable s k n i elem) : Place n := t.elim h.typed h.typed

theorem visible (h : Names s) (t : Visible s k n i) : Place n := let ⟨_,r⟩ := t; h.readable r

theorem ref (h : Names s) (t : Ref s n elem i) : Place n := h.typed t.1

theorem word (h : Names s) (t : SystemOp.Word s n a) : Word n := by
  cases t with
  | literal num => exact .inr ⟨_,num⟩
  | register _ p => exact .inl (h.typed p)

end Names
end ViveProofs.CoreSyntax.StorageOp
