-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows

/-!
# C-LEX-001 · Physical lines

Offsets are byte offsets in the UTF-8 encoding of the input. A line ends
before the first LF at or after its start, or at EOF. The caller chooses
whether to read an empty line. Tokenization takes the interval before the
terminator, so a quote cannot span a physical line in a Core module.
-/

namespace ViveProofs.CoreSyntax
open Vive.Source

/-- Used only at offsets inside the source. -/
def byte (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUtf8Byte i h else 0

theorem byte_at (s : String) (i : Nat) (h : i < s.utf8ByteSize) :
    byte s i = s.getUtf8Byte i h := by simp [byte, h]

structure LineBoundary (s : String) (first stop : Nat) : Prop where
  ordered : first ≤ stop
  valid : stop ≤ s.utf8ByteSize
  before : ∀ i, first ≤ i → i < stop → byte s i ≠ 10
  atEnd : stop < s.utf8ByteSize → byte s stop = 10

theorem LineBoundary.unique (a : LineBoundary s first i) (b : LineBoundary s first j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (b.before i a.ordered lt (a.atEnd (Nat.lt_of_lt_of_le lt b.valid))).elim
  · exact eq
  · exact (a.before j b.ordered gt (b.atEnd (Nat.lt_of_lt_of_le gt a.valid))).elim

theorem lineEnd_boundary (s : String) (first : Nat) (valid : first ≤ s.utf8ByteSize) :
    LineBoundary s first (lineEnd s first) := by
  rw [lineEnd,Vive.Text.walkBytes]
  by_cases inside : first < s.utf8ByteSize
  · rw [dif_pos inside, ← byte_at _ _ inside]
    change LineBoundary s first (if (byte s first == 10) then first else lineEnd s (first + 1))
    by_cases lf : byte s first = 10
    · simp only [lf, beq_self_eq_true, ↓reduceIte]
      exact ⟨by omega, valid, by intros; omega, fun _ => lf⟩
    · rw [if_neg (by simpa using lf)]
      have rest := lineEnd_boundary s (first + 1) (by omega)
      refine ⟨Nat.le_trans (by omega) rest.ordered, rest.valid, ?_, rest.atEnd⟩
      intro i lo hi
      by_cases same : first = i
      · exact same ▸ lf
      · exact rest.before i (by omega) hi
  · rw [dif_neg inside]
    exact ⟨by omega, valid, by intros; omega, fun h => (inside h).elim⟩
termination_by s.utf8ByteSize - first

theorem lineEnd_iff (firstValid : first ≤ s.utf8ByteSize) :
    lineEnd s first = stop ↔ LineBoundary s first stop :=
  ⟨fun h => h ▸ lineEnd_boundary s first firstValid, (lineEnd_boundary s first firstValid).unique⟩

end ViveProofs.CoreSyntax
