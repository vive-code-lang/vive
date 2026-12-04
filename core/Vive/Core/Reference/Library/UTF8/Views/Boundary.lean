-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Scan
import Vive.Core.Reference.Library.UTF8.Unicode

/-! On a valid UTF-8 sequence, character boundaries are exactly
    the offsets at which both parts are themselves complete
    sequences of shortest Unicode scalar encodings. -/
namespace Vive.Core.Reference.Library.UTF8

def Boundary (f : Octets) (n i : Nat) := i=n ∨ i<n ∧ ¬continuation (f i).toNat
instance (f n i) : Decidable (Boundary f n i) := inferInstanceAs (Decidable (_ ∨ _))

variable {f : Octets} {n i : Nat}
theorem Boundary.fits (h : Boundary f n i) : i≤n := by unfold Boundary at h; omega
theorem Clean.start (h : Clean f n) : Boundary f n 0 := by
  cases h with
  | empty => exact .inl rfl
  | more s _ =>
    refine .inr ⟨s.positive,?_⟩
    have b := s.begins
    unfold lead head at b
    unfold continuation
    omega
theorem Boundary.shift (h : k ≤ i) (fit : k≤n) :
    Boundary (next f k) (n-k) (i-k) ↔ Boundary f n i := by
  unfold Boundary next
  simp only [Nat.add_sub_of_le h,show (i-k=n-k)=(i=n) from propext (by omega),
    show (i-k<n-k)=(i<n) from propext (by omega)]
theorem Clean.carve (h : Clean f n) (hit : Boundary f n i) : Clean f i ∧ Clean (next f i) (n-i) := by
  induction h generalizing i with
  | empty =>
    have := hit.fits
    cases i
    · exact ⟨.empty _,.empty _⟩
    · omega
  | @more f n scalar rest ih =>
    by_cases z : i=0
    · subst i; simp only [next_zero,Nat.sub_zero]; exact ⟨.empty _,.more scalar rest⟩
    have fit := scalar.fits
    have le : size f ≤ i := by
      by_cases inside : i<size f
      · have cont := valid_cont (scalar.bytes i (by omega) inside)
        rcases hit with eq | ⟨_,no⟩
        · omega
        · exact (no cont).elim
      · omega
    obtain ⟨left,right⟩ := ih ((Boundary.shift le fit).mpr hit)
    refine ⟨.more (scalar.sized le) left,?_⟩
    rw [next_more,Nat.add_sub_of_le le,show n-size f-(i-size f)=n-i by omega] at right
    exact right
theorem Clean.boundary (h : Clean f n) : Boundary f n i ↔ i≤n ∧ Clean f i ∧ Clean (next f i) (n-i) := by
  refine ⟨fun b => ⟨b.fits,h.carve b⟩,?_⟩
  rintro ⟨le,_,rest⟩
  exact (Boundary.shift (Nat.le_refl _) le).mp (by simpa using rest.start)
theorem Clean.part (h : Clean f n) (a : Boundary f n i) (b : Boundary f n j) (le : i≤j) :
    Clean (next f i) (j-i) :=
  ((h.carve a).2.carve ((Boundary.shift le a.fits).mpr b)).1

end Vive.Core.Reference.Library.UTF8
