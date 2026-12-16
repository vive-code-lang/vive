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

theorem bands_flat (step first n : Nat) (positive : 0 < step) :
    bands step first (n-step) = List.range' first ((n-first-1)/step*step) := by
  rw [bands]
  split
  · rw [bands_flat step (first+step) n positive]
    have width : n-first-1 = (n-(first+step)-1) + step := by omega
    rw [width,Nat.add_div_right _ positive,Nat.add_mul]
    rw [Nat.one_mul,Nat.add_comm (_ * step) step]
    simp
  · have small : n-first-1 < step := by omega
    simp [Nat.div_eq_of_lt small]
termination_by (n-step)-first
decreasing_by omega

def spans (n step phase : Nat) :=
  let skip := step - phase%step
  let k := 2*step
  if k < n then
    if step == 8 then
      List.range step ++ List.range' (n-k) k ++ List.range' skip ((n-skip-1)/k*k)
    else
      List.range' (n-step) step ++ bands step skip (n-step) ++ List.range step
  else List.range' (n-step) step ++ List.range step

private theorem rounded (w k : Nat) (pos : 0 < k) :
    w/k*k ≤ w ∧ w < w/k*k+k := by
  have lower := Nat.mod_lt w pos
  have upper := Nat.mod_add_div w k
  rw [Nat.mul_comm k] at upper
  omega

theorem spans_cover (fit : step ≤ n) (positive : 0 < step) :
    i ∈ spans n step phase ↔ i < n := by
  simp only [spans,bands_flat _ _ _ positive]
  split
  · have small := rounded (n-(step-phase%step)-1) step positive
    have wide := rounded (n-(step-phase%step)-1) (2*step) (by omega)
    split <;> simp only [List.mem_append,List.mem_range,List.mem_range'_1] <;> omega
  · simp only [List.mem_append,List.mem_range,List.mem_range'_1]
    omega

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
