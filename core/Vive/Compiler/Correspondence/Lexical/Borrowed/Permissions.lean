-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Supply

/-! Procedure formals grant access to named descriptors. A mutable
    formal or store requires an editable byte root. Every call may
    delegate only capabilities held by its immediate caller. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Borrowed

def edit (k : Surface.ViewKind) := k == .mutableBytes

def grants (k : Surface.ViewKind) (write : Bool) := !write || edit k

def Formals.permits (fs : Formals) (name : String) (write : Bool) :=
  fs.any fun f => match f with
    | .word => false
    | .view n k => n == name && grants k write

def Formals.access (ps : Formals) (root : String) (kind : Access) := ps.permits root (kind == .store)

def Formals.lends (parent : Formals) : Formals → List Loan → Bool
  | [],[] => true
  | .word::ps,ls => lends parent ps ls
  | .view _ k::ps,l::ls => parent.permits l.name (edit k) && lends parent ps ls
  | _,_ => false

theorem Formals.permits_iff {write : Bool} {fs : Formals} : fs.permits n write ↔ ∃ k, Formal.view n k ∈ fs ∧ grants k write := by
  unfold permits
  rw [List.any_eq_true]
  constructor
  · rintro ⟨_|⟨x,k⟩,hit,test⟩
    · cases test
    obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp test
    rw [eq_of_beq eq] at hit
    exact ⟨k,hit,yes⟩
  · rintro ⟨k,hit,yes⟩
    exact ⟨_,hit,by simp [yes]⟩

theorem Formals.delegate {write : Bool} {fs : Formals} (p : fs.permits n (edit k)) (ok : grants k write) : fs.permits n write := by
  obtain ⟨v,hit,inside⟩ := permits_iff.mp p
  refine permits_iff.mpr ⟨v,hit,?_⟩
  cases write <;> cases e : edit k <;> simp_all [grants]

end Borrowed

end Vive.Compiler.Correspondence.Lexical
