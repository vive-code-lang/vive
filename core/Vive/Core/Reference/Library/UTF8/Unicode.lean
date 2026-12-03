-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Scalar

/-! The lead-specific second-byte intervals are equivalent to
    three independent Unicode conditions on the decoded number.
    It must use the shortest width, avoid U+D800..U+DFFF, and
    lie at or below U+10FFFF. -/
namespace Vive.Core.Reference.Library.UTF8

def number (a b c d : Nat) : Nat :=
  if a<128 then a else if a<224 then (a-192)*64+(b-128)
  else if a<240 then (a-224)*4096+(b-128)*64+(c-128)
  else (a-240)*262144+(b-128)*4096+(c-128)*64+(d-128)
def codePoint (f : Octets) := number (head f) (f 1).toNat (f 2).toNat (f 3).toNat
def unicode (x : Nat) := x ≤ 1114111 ∧ (x<55296 ∨ 57344≤x)
def minValue (w : Nat) : Nat := if w=1 then 0 else if w=2 then 128 else if w=3 then 2048 else 65536
def header (a : Nat) := a<128 ∨ 192≤a ∧ a≤247
def tailBytes (w b c d : Nat) := (1<w → continuation b) ∧ (2<w → continuation c) ∧ (3<w → continuation d)
def canonical (a b c d : Nat) :=
  header a ∧ tailBytes (width a) b c d ∧ unicode (number a b c d) ∧ minValue (width a) ≤ number a b c d

private def table (a b c d : Nat) :=
  lead a ∧ (1<width a → first a b) ∧ (2<width a → continuation c) ∧ (3<width a → continuation d)

private theorem classify (a b c d : Nat) : table a b c d ↔ canonical a b c d := by
  unfold table canonical tailBytes number minValue unicode lead header continuation first low high width
  by_cases i : a<128
  · simp [i]; omega
  by_cases j : a<224
  · simp [i,j,show a≠224 by omega,show a≠237 by omega,show a≠240 by omega,show a≠244 by omega]; omega
  by_cases k : a<240
  · simp only [i,j,k,show a≠240 by omega,show a≠244 by omega,↓reduceIte]
    by_cases t : a=224 <;> by_cases u : a=237 <;> simp [t,u] <;> omega
  · simp only [i,j,k,show a≠224 by omega,show a≠237 by omega,↓reduceIte]
    by_cases t : a=240 <;> by_cases u : a=244 <;> simp [t,u] <;> omega

theorem scalar_iff {f : Octets} : Scalar f n ↔ size f ≤ n ∧ canonical (head f) (f 1).toNat (f 2).toNat (f 3).toNat := by
  rw [←classify]
  constructor
  · intro h
    exact ⟨h.fits,h.begins,h.bytes 1 (by decide),h.bytes 2 (by decide),h.bytes 3 (by decide)⟩
  · rintro ⟨n,head,x,y,z⟩
    refine ⟨head,n,?_⟩
    intro i lo hi
    have w := length f
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl
    · exact x hi
    · exact y hi
    · exact z hi

theorem Scalar.unicode (h : Scalar f n) : UTF8.unicode (codePoint f) ∧ minValue (size f) ≤ codePoint f :=
  (scalar_iff.mp h).2.2.2

end Vive.Core.Reference.Library.UTF8
