-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import ViveProofs.Parser.Layout.Emission.Inline

/-! Call normalization selects the same boundary as line emission
    while the authored operand spacing is intact. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls (statement inlineStart sameLine tested?)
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
  (if ts[i]!.text == "then" && i != 0 && sameLine ts (i-1) i then k = i+1 else tested? ts i = some k) ∧
    i < k ∧ k < limit

def Start (ts : Array Token) (limit i j : Nat) :=
  SegmentHead ts limit i j ∨ ((∀ k, ¬SegmentHead ts limit i k) ∧ InlineStart ts limit i j)

theorem statement_iff : statement ts i limit = j ↔ Start ts limit i j := by
  simp only [statement,Start,SegmentHead,←inlineStart_iff,Bool.and_eq_true,decide_eq_true_eq]
  cases tested? ts i <;> simp only [Option.getD]
  all_goals split <;> split <;> simp_all <;> omega

theorem Start.bounds (h : Start ts limit i j) : i ≤ j ∧ j ≤ max i limit := by
  rcases h with ⟨_,lo,hi⟩ | ⟨_,h⟩
  · omega
  · exact h.bounds

end ViveProofs.Parser.Layout.Calls
