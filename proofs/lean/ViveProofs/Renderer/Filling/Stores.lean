-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! The stores in a repeated fill may overlap because every write
    copies the same captured seed. Alignment affects where the middle
    loop starts. Safety and coverage hold at every possible phase. -/
namespace Vive.C.Filling

def bands (step first last : Nat) : List Nat :=
  if 0 < step ∧ first < last then
    List.range' first step ++ bands step (first+step) last
  else []
termination_by last - first
decreasing_by omega

private theorem band_cover (step first last i : Nat) (positive : 0 < step) :
    (first ≤ i → i < last → i ∈ bands step first last) ∧
      (i ∈ bands step first last → first ≤ i ∧ i < last+step) := by
  rw [bands]
  split
  · have ih := band_cover step (first+step) last i positive
    rw [List.mem_append,List.mem_range'_1]
    constructor
    · intro lo hi
      by_cases now : i < first+step
      · exact .inl ⟨lo,now⟩
      · exact .inr (ih.1 (by omega) hi)
    · rintro (here | there)
      · omega
      · have := ih.2 there; omega
  · simp;omega
termination_by last - first
decreasing_by omega

def spans (n step phase : Nat) :=
  let inner := if 2*step < n then bands step (step - phase%step) (n - step) else []
  List.range' (n-step) step ++ inner ++ List.range step

theorem spans_cover (fit : step ≤ n) (positive : 0 < step) :
    i ∈ spans n step phase ↔ i < n := by
  unfold spans
  have bounded := Nat.mod_lt phase positive
  simp only [List.mem_append,List.mem_range,List.mem_range'_1]
  split
  · have ih := band_cover step (step-phase%step) (n-step) i positive
    constructor
    · rintro ((high | middle) | low)
      · omega
      · have := ih.2 middle; omega
      · omega
    · intro inside
      by_cases low : i < step
      · exact .inr low
      by_cases high : n-step ≤ i
      · exact .inl (.inl ⟨high,by omega⟩)
      exact .inl (.inr (ih.1 (by omega) (by omega)))
  · simp only [List.not_mem_nil,or_false];omega

def short (n : Nat) : Nat → List Nat
  | 0 => List.range 4 ++ if 4 < n then List.range' (n-4) 4 else []
  | power+1 =>
    let k := 2^(power+3)
    if k < n then List.range k ++ List.range' (n-k) k else short n power

private theorem short_cover (power : Nat) (pos : 4 ≤ n) (bound : n ≤ 2^(power+3)) :
    i ∈ short n power ↔ i < n := by
  induction power with
  | zero => rw [short]; split <;> simp [List.mem_range'_1] <;> omega
  | succ p ih =>
    rw [short]
    split
    · rw [List.mem_append,List.mem_range,List.mem_range'_1]
      rw [Nat.pow_succ] at bound
      omega
    · exact ih (by omega)

def stores (p n phase : Nat) : List Nat :=
  if n=0 then []
  else if n < 4 then [0,n/2,n-1]
  else if 2^(p+3) < n then spans n (2^(p+3)) phase
  else short n p

theorem stores_cover : i ∈ stores p n phase ↔ i < n := by
  simp only [stores]
  split
  · subst n; simp
  split
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  split
  · exact spans_cover (by omega) (Nat.pow_pos (by decide))
  · exact short_cover p (by omega) (by omega)

end Vive.C.Filling
