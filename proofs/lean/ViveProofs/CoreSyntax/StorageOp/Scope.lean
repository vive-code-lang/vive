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

def Named (s : OperandScope) (w : String) := ∀ i, SystemOp.Place s w i → Place w

namespace Named

theorem place (h : Named s n) (t : SystemOp.Place s n i) : Place n := h i t

theorem loan (h : Named s n) (t : Loan s n ty i) : Place n := h i t.1.1

theorem typed (h : Named s n) (t : Typed s n ty i) : Place n := h _ t.1

theorem owned (h : Named s n) (t : Owned s k n i) : Place n := let ⟨_,p⟩ := t; h.typed p

theorem readable (h : Named s n) (t : Readable s k n i elem) : Place n := t.elim h.typed h.typed

theorem visible (h : Named s n) (t : Visible s k n i) : Place n := let ⟨_,r⟩ := t; h.readable r

theorem ref (h : Named s n) (t : Ref s n elem i) : Place n := h.typed t.1

theorem word (h : Named s n) (t : SystemOp.Word s n a) : Word n := by
  cases t with
  | literal num => exact .inr ⟨_,num⟩
  | register _ p => exact .inl (h.typed p)

end Named

def Names (s : OperandScope) := ∀ w, Named s w

/-- Only registers actually spelled in this command need a
    source-level name. Compiler-created slots may coexist. -/
def NamesOn (s : OperandScope) (ws : List String) := ∀ w ∈ ws, Named s w

theorem Names.on (s : Names scope) (ws : List String) : NamesOn scope ws := fun w _ => s w

theorem NamesOn.get (names : NamesOn scope ws) (n : String) (mem : n ∈ ws := by simp) : Named scope n :=
  names n mem

theorem NamesOn.tail (names : NamesOn scope (x::xs)) : NamesOn scope xs :=
  fun w m => names w (.tail _ m)

macro "expose_names " h:ident : tactic =>
  `(tactic|
    (simp only [NamesOn,List.forall_mem_cons] at $h:ident
     repeat' rcases ($h:ident) with ⟨_, $h:ident⟩))

macro "named_operand" : tactic =>
  `(tactic| first
    | (apply Named.typed <;> assumption)
    | (apply Named.word <;> assumption)
    | (apply Named.visible <;> assumption)
    | (apply Named.owned <;> assumption)
    | (apply Named.readable <;> assumption)
    | (apply Named.ref <;> assumption)
    | (apply Named.place <;> assumption)
    | (apply Named.loan <;> assumption))

/-- Expand the visible names once, then establish each operand's
    lexical role from its slot or word witness. -/
macro "lexical_operands " names:ident : tactic => `(tactic| (
  expose_names $names
  repeat' apply And.intro
  all_goals first | rfl | named_operand | skip
))

namespace Names

theorem ofProc (d : Proc) (h : ∀ w ∈ SystemOp.names d, Place w) : Names (.ofProc d) := by
  intro w i m
  obtain ⟨bound,eq,_⟩ := (SystemOp.place_iff d).mp m
  apply h
  rw [←eq]
  exact List.getElem_mem ..

theorem typed (h : Names s) (t : Typed s n ty i) : Place n := (h n).typed t

theorem owned (h : Names s) (t : Owned s k n i) : Place n := (h n).owned t

theorem readable (h : Names s) (t : Readable s k n i elem) : Place n := (h n).readable t

theorem visible (h : Names s) (t : Visible s k n i) : Place n := (h n).visible t

theorem ref (h : Names s) (t : Ref s n elem i) : Place n := (h n).ref t

theorem word (h : Names s) (t : SystemOp.Word s n a) : Word n := (h n).word t

end Names
end ViveProofs.CoreSyntax.StorageOp
