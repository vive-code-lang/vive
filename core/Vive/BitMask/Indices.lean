-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask

/-! Enumerate a frame mask in slot order. A singleton needs only its
    position. For larger sets, scan nonempty words from high to low and
    prepend each match, without building a list of candidate slots. -/
namespace Vive.BitMask

/-- Positions set in the mask, in frame order. -/
abbrev indices (width : Nat) (mask : BitMask) :=
  (List.range width).filter mask.testBit

theorem mem_ofList : (ofList xs).testBit i ↔ i ∈ xs := by
  have build (xs : List Nat) (mask : Nat) :
      (xs.foldl (fun m j => m ||| bit j) mask).testBit i ↔ mask.testBit i ∨ i ∈ xs := by
    induction xs generalizing mask with
    | nil => simp
    | cons j xs ih =>
      rw [List.foldl_cons,ih]
      simp [bit,Nat.one_shiftLeft,Nat.testBit_two_pow,or_assoc,eq_comm (a:=j)]
  simp [ofList,build]

theorem indices_filter (width : Nat) (keep : Nat → Bool) :
    indices width (ofList ((List.range width).filter keep)) = (List.range width).filter keep := by
  apply List.filter_congr
  intro i h
  exact Bool.eq_iff_iff.mpr (by simp [mem_ofList,h])

theorem indices_inter (width mask dead : Nat) :
    indices width (mask &&& dead) = (indices width mask).filter (mask &&& dead).testBit := by
  unfold indices
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  cases h : mask.testBit i <;> simp [Nat.testBit_and,h]

private theorem clip (wide : k ≤ width) (small : mask < 2^k) :
    indices width mask = indices k mask := by
  obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le wide
  unfold indices
  rw [List.range_add,List.filter_append]
  have skip : ((List.range more).map (k+·)).filter mask.testBit = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    have bound := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right k j)
    simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small bound)]
  rw [skip,List.append_nil]

private theorem single (i width : Nat) :
    indices width (bit i) = if i < width then [i] else [] := by
  induction width with
  | zero => simp [indices]
  | succ n ih =>
    unfold indices at *
    rw [List.range_succ,List.filter_append,ih]
    by_cases hit : i = n
    · simp [hit,bit,Nat.one_shiftLeft]
    · simp [hit,bit,Nat.one_shiftLeft,show (i < n+1) = (i < n) by simp; omega]

private def scan (word : UInt64) (start : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k+1, acc =>
    let acc := if wordContains word k then (start+k) :: acc else acc
    scan word start k acc

private theorem scan_eq (mask start n : Nat) (acc : List Nat) (fits : n ≤ 64) :
    scan mask.toUInt64 start n acc = (indices n mask).map (start+·) ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ k ih =>
    have bit_eq : wordContains mask.toUInt64 k = mask.testBit k := by
      rw [wordContains_nat _ (by omega)]
      change (mask % 2^64).testBit k = _
      rw [Nat.testBit_mod_two_pow]
      simp [show k < 64 by omega]
    rw [scan,ih _ (by omega),bit_eq]
    cases h : mask.testBit k <;> simp [indices,List.range_succ,h,List.append_assoc]

private theorem divide (mask start n : Nat) :
    indices (start+n) mask = indices start mask ++ (indices n (mask >>> start)).map (start+·) := by
  have shifted : (mask >>> start).testBit = fun i => mask.testBit (start+i) := by
    funext i
    rw [Nat.testBit_shiftRight]
  simp [indices,List.range_add,List.filter_map,shifted,Function.comp_def]

private def collect (mask : BitMask) (width : Nat) (acc : List Nat) : List Nat :=
  if width ≤ 64 then scan mask.toUInt64 0 width acc else
    let start := (width-1)/64*64
    let word := (mask >>> start).toUInt64
    let tail := if word == 0 then acc else scan word start (width-start) acc
    collect mask start tail
termination_by width
decreasing_by omega

private theorem collect_eq (mask width : Nat) (acc : List Nat) :
    collect mask width acc = indices width mask ++ acc := by
  induction width,acc using collect.induct mask with
  | case1 width acc small => simp [collect,small,scan_eq mask 0 width acc small]
  | case2 width acc big start word tail ih =>
    have fits : width - start ≤ 64 := by unfold start; omega
    have width_eq : width = start + (width-start) := by unfold start; omega
    have last : tail = scan word start (width-start) acc := by
      unfold tail
      split
      · rename_i zero
        have empty := scan_eq 0 start _ acc fits
        have noBits : indices (width-start) 0 = [] := by simp [indices]
        simpa [noBits,beq_iff_eq.mp zero] using empty.symm
      · rfl
    rw [collect,if_neg big]
    change collect mask start tail = _
    rw [ih,last,show word = (mask >>> start).toUInt64 from rfl,scan_eq _ _ _ _ fits]
    conv => rhs; rw [width_eq,divide]
    simp only [List.append_assoc]

private def gathered (width : Nat) (mask : BitMask) :=
  if mask == 0 then [] else
  let top := mask.log2
  if mask == bit top then if top < width then [top] else []
  else collect mask (min width (top+1)) []

@[csimp] private theorem indices_eq : indices = gathered := by
  funext width mask
  unfold gathered
  split
  · rename_i zero
    simp [beq_iff_eq.mp zero,indices]
  dsimp only
  split
  · rename_i only
    conv => lhs; rw [beq_iff_eq.mp only,single]
  · simp only [collect_eq,List.append_nil]
    by_cases wide : mask.log2+1 ≤ width
    · rw [Nat.min_eq_right wide,clip wide Nat.lt_log2_self]
    · simp [Nat.min_eq_left (by omega : width ≤ mask.log2+1)]

end Vive.BitMask
