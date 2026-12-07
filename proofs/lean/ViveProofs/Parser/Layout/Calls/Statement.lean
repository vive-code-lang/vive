-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import ViveProofs.Parser.Layout.Emission.Inline

/-! Call normalization selects the same boundary as line emission
    while the authored operand spacing is intact. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls (statement inlineStart segmentStart?)
open Vive.Surface.Frame.Logical.Layout (inlineStatement?)

def Child (ts : Array Token) (i limit k : Nat) :=
  (ts[i]!.text = "if" ∨ ts[i]!.text = "else") ∧ Emission.Child (ts.extract i limit) false k

def InlineStart (ts : Array Token) (limit i j : Nat) :=
  ((∀ k, ¬ Child ts i limit k) ∧ i = j) ∨ ∃ k, Child ts i limit k ∧ i+k+1 = j

theorem inlineStart_iff : inlineStart ts i limit = j ↔ InlineStart ts limit i j := by
  simp only [inlineStart,InlineStart,Child,Bool.or_eq_true,beq_iff_eq,←Emission.child_iff]
  split <;> cases inlineStatement? (ts.extract i limit) false <;> simp_all

theorem InlineStart.bounds (h : InlineStart ts limit i j) : i ≤ j ∧ j ≤ max i limit := by
  rcases h with ⟨_,rfl⟩ | ⟨k,⟨_,hit⟩,rfl⟩
  · omega
  · have := hit.nonempty
    simp only [Array.size_extract] at this
    omega

def SegmentHead (ts : Array Token) (limit i k : Nat) :=
  segmentStart? ts i = some k ∧ i < k ∧ k < limit

def Start (ts : Array Token) (limit i j : Nat) :=
  SegmentHead ts limit i j ∨ ((∀ k, ¬SegmentHead ts limit i k) ∧ InlineStart ts limit i j)

theorem statement_iff : statement ts i limit = j ↔ Start ts limit i j := by
  cases h : segmentStart? ts i with
  | none => simp [statement,Start,SegmentHead,h,inlineStart_iff]
  | some k =>
    by_cases valid : i < k ∧ k < limit
    · have head : SegmentHead ts limit i k := ⟨h,valid⟩
      have found : statement ts i limit = k := by simp [statement,h,valid.1,valid.2]
      constructor
      · intro hit
        rw [found] at hit
        exact .inl (hit ▸ head)
      · rintro (⟨at_,_⟩ | ⟨no,_⟩)
        · exact found.trans (Option.some.inj (h.symm.trans at_))
        · exact (no k head).elim
    · have no : ∀ a, ¬SegmentHead ts limit i a := by
        rintro a ⟨at_,v⟩
        exact valid ((Option.some.inj (at_.symm.trans h)) ▸ v)
      have raw : statement ts i limit = inlineStart ts i limit := by simp [statement,h,valid]
      rw [raw,inlineStart_iff]
      constructor
      · intro ok; exact .inr ⟨no,ok⟩
      · rintro (bad | ⟨_,ok⟩)
        · exact (no j bad).elim
        · exact ok

theorem Start.bounds (h : Start ts limit i j) : i ≤ j ∧ j ≤ max i limit := by
  rcases h with ⟨_,lo,hi⟩ | ⟨_,h⟩
  · omega
  · exact h.bounds

end ViveProofs.Parser.Layout.Calls
