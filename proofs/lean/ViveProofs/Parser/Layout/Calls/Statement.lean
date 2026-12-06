-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import ViveProofs.Parser.Layout.Emission.Inline

/-! Call normalization selects the same boundary as line emission
    while the authored operand spacing is intact. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls (statement)
open Vive.Surface.Frame.Logical.Layout (thenStatement?)

def Child (ts : Array Token) (i limit k : Nat) :=
  (ts[i]!.text = "if" ∨ ts[i]!.text = "else") ∧ Emission.Inline (ts.extract i limit) false k

def Start (ts : Array Token) (limit i j : Nat) :=
  ((∀ k, ¬ Child ts i limit k) ∧ i = j) ∨ ∃ k, Child ts i limit k ∧ i+k+1 = j

theorem statement_iff : statement ts i limit = j ↔ Start ts limit i j := by
  simp only [statement,Start,Child,Bool.or_eq_true,beq_iff_eq,←Emission.inline_iff]
  split <;> cases thenStatement? (ts.extract i limit) false <;> simp_all

theorem Start.bounds (h : Start ts limit i j) : i ≤ j ∧ j ≤ max i limit := by
  rcases h with ⟨_,rfl⟩ | ⟨k,⟨_,hit⟩,rfl⟩
  · omega
  · have := hit.nonempty
    simp only [Array.size_extract] at this
    omega

end ViveProofs.Parser.Layout.Calls
