-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Parser

/-! Each actual memcpy stays inside the source and destination extents.
The union of its destination intervals is the entire result, including
when the first and last writes overlap. -/
namespace ViveProofs.Renderer.Copying

open Vive.C.Copying

def Covered (ps : List Segment) (i : Nat) := ∃ p ∈ ps, p.includes i
instance : Decidable (Covered ps i) := by unfold Covered; infer_instance

structure Complete (n : Nat) (ps : List Segment) : Prop where
  valid : ∀ p ∈ ps, p.offset+p.width ≤ n
  all : ∀ i, i < n → Covered ps i

theorem Complete.exact (h : Complete n ps) : Covered ps i ↔ i < n := by
  refine ⟨?_,h.all i⟩
  rintro ⟨p,member,hit⟩
  exact Nat.lt_of_lt_of_le hit.2 (h.valid p member)

private theorem empty : Complete 0 [] := ⟨by simp,by simp⟩

private theorem full : Complete n [⟨0,n⟩] := ⟨by simp,by simp [Covered,Segment.includes]⟩

private theorem pair (small : width ≤ n) (large : n ≤ width+width) :
    Complete n [⟨0,width⟩,⟨n-width,width⟩] := by
  constructor
  · simp; omega
  · intro i lt
    simp [Covered,Segment.includes]
    omega

private theorem halves (fit : count*elem ≤ maxSize) (lo : k ≤ count) (hi : count ≤ k+k) :
    Complete (count*elem)
      (expected.ends.map (Anchor.segment (count*elem % (maxSize+1)) (k*elem % (maxSize+1)))) := by
  have a := Nat.mul_le_mul_right elem lo
  have b := Nat.mul_le_mul_right elem hi
  rw [Nat.add_mul] at b
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le fit),Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.le_trans a fit))]
  exact pair a b

theorem plan (fit : count*elem ≤ maxSize) : Complete (count*elem) (expected.parts maxSize count elem) := by
  by_cases a : count > 16
  · have size := Nat.mod_eq_of_lt (Nat.lt_succ_of_le fit)
    by_cases large : count*elem > 64
    · simpa [Library.parts,expected,Branch.takes,a,size,large] using full (n := count*elem)
    by_cases many : count > 32
    · by_cases zero : elem = 0
      · simpa [Library.parts,expected,Branch.takes,Anchor.segment,a,zero,many] using
          pair (n := 0) (width := 0) (by omega) (by omega)
      have lower := Nat.mul_le_mul_left count (show 1 ≤ elem by omega)
      simp only [Nat.mul_one] at lower
      simpa [Library.parts,expected,Branch.takes,a,size,large,many] using
        halves (k := 32) fit (by omega) (by omega)
    simpa [Library.parts,expected,Branch.takes,a,size,large,many] using
      halves (k := 16) fit (by omega) (by omega)
  have small : ¬ count > 32 := by omega
  by_cases b : count ≥ 8
  · simpa [Library.parts,expected,Branch.takes,a,small,b] using halves fit b (by omega)
  by_cases c : count ≥ 4
  · simpa [Library.parts,expected,Branch.takes,a,small,b,c] using halves fit c (by omega)
  by_cases d : count ≥ 2
  · simpa [Library.parts,expected,Branch.takes,a,small,b,c,d] using halves fit d (by omega)
  have finish : count = 1 ∨ count = 0 := by omega
  rcases finish with rfl | rfl
  · simpa [Library.parts,expected,Branch.takes] using full (n := elem)
  · simpa [Library.parts,expected,Branch.takes] using empty

end ViveProofs.Renderer.Copying
