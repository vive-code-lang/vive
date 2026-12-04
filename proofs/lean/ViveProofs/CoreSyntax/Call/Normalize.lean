-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Invocation

/-! Structured text normalization. A call with result forwarding stays
    textual until place expansion. A successfully parsed ordinary call
    retains the exact binding and continuation when read back. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Source

private theorem Invokes.command (h : Invokes ws inv) : ws.head? = some "call" := by
  obtain ⟨_,rfl,_⟩ := h
  rfl

theorem ofWords_iff : Instruction.ofWords ws = .invoke inv ↔ "=>" ∉ ws ∧ Invokes ws inv := by
  unfold Instruction.ofWords
  constructor
  · intro h
    split at h
    · rename_i ordinary
      have plain : "=>" ∉ ws := by simpa using (Bool.and_eq_true_iff.mp ordinary).2
      split at h
      · rename_i hit
        cases h
        exact ⟨plain, call_iff.mp hit⟩
      · contradiction
    · contradiction
  · rintro ⟨plain,h⟩
    simp [plain,h.command,call_iff.mpr h]

private theorem ofWords_text (h : Instruction.ofWords ws = .text preserved) : preserved = ws := by
  unfold Instruction.ofWords at h
  split at h
  · split at h <;> cases h
    rfl
  · cases h; rfl

private theorem ofWords_bare (ws c) : Instruction.ofWords ws ≠ .supplied c := by
  unfold Instruction.ofWords
  split
  · split <;> intro h <;> cases h
  · intro h; cases h

theorem call_normalize (ws : List String) : (Instruction.ofWords ws).call? = (Instruction.text ws).call? := by
  cases h : Instruction.ofWords ws with
  | supplied c => exact (ofWords_bare ws c h).elim
  | text text => rw [ofWords_text h]
  | invoke inv =>
    obtain ⟨_,parsed⟩ := ofWords_iff.mp h
    rw [call_iff.mpr parsed]
    rfl

/-- Rendering the normalized instruction and reading the call back
    preserves the entire result, including errors. -/
theorem words_normalize (ws : List String) :
    (Instruction.text (Instruction.ofWords ws).words).call? = (Instruction.text ws).call? := by
  cases h : Instruction.ofWords ws with
  | supplied c => exact (ofWords_bare ws c h).elim
  | text text => rw [ofWords_text h]; rfl
  | invoke inv =>
    obtain ⟨_,parsed⟩ := ofWords_iff.mp h
    rw [call_iff.mpr parsed,parsed.reparse]

theorem normalize_idempotent (ws : List String) :
    Instruction.ofWords (Instruction.ofWords ws).words = Instruction.ofWords ws := by
  cases h : Instruction.ofWords ws with
  | supplied c => exact (ofWords_bare ws c h).elim
  | text text =>
    have eq := ofWords_text h
    subst text
    exact h
  | invoke inv =>
    obtain ⟨no,parsed⟩ := ofWords_iff.mp h
    apply ofWords_iff.mpr
    refine ⟨?_,parsed.print⟩
    intro mark
    rcases parsed.tokens mark with hit | keyword | dash <;> contradiction

end ViveProofs.CoreSyntax.Call
