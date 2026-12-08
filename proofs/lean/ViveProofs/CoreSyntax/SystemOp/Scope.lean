-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes
import ViveProofs.CoreSyntax.Decode.Words
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.CoreSyntax.Argument

/-! The compiler's operand hash table denotes first-occurrence
    positions in the physical slot list. Word operands select
    a checked literal or a named word in that list. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core
open Check (OperandScope resolveOp)

private theorem lookup (xs : List String) (i : Nat) (w : String) :
    (xs.zipIdx i).lookup w = (xs.findIdx? (· == w)).map (i + ·) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.lookup,ih,List.findIdx?_cons]
    by_cases h : x = w
    · simp [h]
    · cases xs.findIdx? (· == w) <;> simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)] <;> omega

def names (d : Proc) := d.slots.map (·.name)

theorem index (d : Proc) (w : String) :
    (OperandScope.ofProc d).index w = Vive.Frontend.nameIndex "slot" w (names d) := by
  rw [OperandScope.index_lookup,lookup]
  unfold names Vive.Frontend.nameIndex
  cases (d.slots.map (·.name)).findIdx? (· == w) <;> simp [pure,Except.pure]
  rfl

def Place (s : OperandScope) (name : String) (i : Nat) := s.index name = .ok i

theorem place_iff (d : Proc) : Place (OperandScope.ofProc d) w i ↔ Index (names d) w i := by
  rw [Place,index,nameIndex_iff]

def Typed (s : OperandScope) (name : String) (ty : Ty) (i : Nat) := Place s name i ∧ (s.slot i).ty = ty

theorem expected : Check.expectTy slot ty = .ok () ↔ slot.ty = ty := by
  unfold Check.expectTy
  split <;> simp_all [pure,Except.pure,throw]

theorem typed_iff : (s : OperandScope).typed n ty = .ok i ↔ Typed s n ty i := by
  unfold OperandScope.typed Typed Place
  simp only [Header.bind_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨x,h,⟨⟩,e,rfl⟩
    exact ⟨h,expected.mp e⟩
  · rintro ⟨h,eq⟩
    exact ⟨i,h,(),expected.mpr eq,rfl⟩

def Unnumbered (w : String) := ¬Physical.HexPrefix w ∧ ¬∃ n, Text.Natural w n

theorem unnumbered : wordLiteral? w = .ok none ↔ Unnumbered w := by
  rw [Physical.outcome_iff]
  exact ⟨fun h => by cases h; constructor <;> assumption,fun h => .operand h.1 h.2⟩

inductive Word (s : OperandScope) (w : String) : Arg → Prop where
  | literal (spelling : Physical.Numeral w n.toNat) : Word s w (.lit n)
  | register (other : Unnumbered w) (place : Typed s w .word i) : Word s w (.reg i)

theorem word_iff : (s : OperandScope).word w = .ok a ↔ Word s w a := by
  constructor
  · intro ok
    unfold OperandScope.word at ok
    obtain ⟨value,read,ok⟩ := Header.bind_iff.mp ok
    cases value with
    | some n => cases ok; exact .literal (Physical.word_iff.mp read)
    | none =>
      change (do return (.reg (←s.typed w .word) : Arg)) = .ok a at ok
      obtain ⟨_,place,ok⟩ := Header.bind_iff.mp ok
      cases ok
      exact .register (unnumbered.mp read) (typed_iff.mp place)
  · intro h
    cases h with
    | literal num => simp [OperandScope.word,Physical.word_iff.mpr num,bind,Except.bind,pure,Except.pure]
    | register nonlit valid => simp [OperandScope.word,unnumbered.mpr nonlit,typed_iff.mpr valid,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.SystemOp
