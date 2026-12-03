-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Model

/-! From an initial power-of-two layout, the capacity planner
    returns the least permitted power covering the request.
    The largest representable power is 2^62. -/
namespace Vive.Core.Reference.Library.WordSet.Growth

def legal (n : Nat) := n=0 ∨ ∃ j≥2,n=2^j
private theorem four (le : 2≤j) : 4≤2^j := Nat.pow_le_pow_of_le (show 1<2 by decide) le
theorem ceiling (l : legal n) (h : n≤limit) : n ≤ 2^62 := by
  rcases l with rfl | ⟨j,_,rfl⟩
  · exact Nat.zero_le _
  · by_cases le : j≤62
    · exact Nat.pow_le_pow_of_le (by decide) le
    · have := Nat.pow_le_pow_of_le (show 1<2 by decide) (show 63≤j by omega)
      unfold limit at h; omega

theorem times (l : legal n) (b : Bool) : legal (size b n) := by
  rcases l with rfl | ⟨j,le,rfl⟩
  · right; exact ⟨2,by decide,by simp [size]⟩
  have large := four le
  cases b
  · right; exact ⟨j+1,by omega,by simp [size,factor,Nat.pow_succ]; omega⟩
  · right; exact ⟨j+2,by omega,by simp [size,factor,Nat.pow_succ]; omega⟩

theorem allowed (cap need : Nat) (l : legal cap) : legal (choose cap need).value := by
  induction cap using choose.induct need with
  | case1 c h => rw [choose,if_pos h]; exact l
  | case2 c h k ih => rw [choose,if_neg h,if_pos k]; exact ih (times l false)
  | case3 c h k => rw [choose,if_neg h,if_neg k]; exact l

private theorem next_le (l : legal c) (h : legal t) (lt : c<t) : size false c ≤ t := by
  rcases h with rfl | ⟨j,le,rfl⟩
  · omega
  have min := four le
  rcases l with rfl | ⟨i,_,rfl⟩
  · exact min
  have cmp : i<j := by
    by_cases p : j≤i
    · have := Nat.pow_le_pow_of_le (show 1<2 by decide) p; omega
    · omega
  have next := Nat.pow_le_pow_of_le (show 1<2 by decide) (show i+1 ≤ j from cmp)
  rw [Nat.pow_succ] at next
  change max 4 (2^i*2) ≤ 2^j; omega

theorem least (c n t : Nat) (l : legal c) (h : legal t) (ok : c≤t) (fit : t≤limit) (large : n≤t) :
    (choose c n).ok = true ∧ (choose c n).value ≤ t := by
  induction c using choose.induct n with
  | case1 c a => rw [choose,if_pos a]; exact ⟨rfl,ok⟩
  | case2 c a b ih =>
    rw [choose,if_neg a,if_pos b]; exact ih (times l false) (next_le l h (by omega))
  | case3 c a b =>
    have lt := next_le l h (show c<t by omega)
    change max 4 (c*2) ≤ t at lt
    change ¬ c≤limit/2 at b
    omega

theorem possible_init (n : Nat) : (choose 0 n).ok ↔ n≤2^62 := by
  constructor
  · intro h
    obtain ⟨_,le,ok⟩ := suits 0 n (Nat.zero_le _)
    rw [if_pos h] at ok
    exact Nat.le_trans ok (ceiling (allowed 0 n (.inl rfl)) le)
  · intro h
    exact (least 0 n (2^62) (.inl rfl) (.inr ⟨62,by decide,rfl⟩) (Nat.zero_le _) (by decide) h).1

end Vive.Core.Reference.Library.WordSet.Growth
