-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeLayout
import ViveProofs.Arithmetic.Order.Point

/-!
# Reflected magnitude keys and unordered sentinels

Both numerical zeros map to the same ordinary comparison key.
For number extrema the negative half of the key space shifts down
one position, ordering negative zero before positive zero. Keys for
all ordered inputs lie strictly between zero and the largest word
of the encoded width. Assigning these endpoints to NaNs prevents
either unordered operand from satisfying a comparison, and puts
the numeric operand first when selecting an extremum.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision Raw Number)
open Floating (Fields Valid magnitude significand)

variable {p : Precision} {v w : Fields}
open Floating (signWeight encoding)

def ceiling (p : Precision) := 2^p.width-1

theorem double_width (p : Precision) : 2^p.width = 2*signWeight p := by cases p <;> decide

theorem whole (p : Precision) (v : Fields) :
    encoding p v = (if v.negative then signWeight p else 0) + magnitude p v := Nat.add_assoc ..

theorem magnitude_lt (h : Valid p v) : magnitude p v < signWeight p := by
  have spec : (p.special+1)*p.unit = signWeight p := by cases p <;> decide
  rw [← spec, Floating.head_lt h]
  exact Nat.lt_succ_of_le h.1

theorem margin (h : Valid p v) (good : ¬nan p v) : magnitude p v + 1 < signWeight p := by
  have hi : p.special*p.unit + 1 < signWeight p := by cases p <;> decide
  have small := mt (Floating.magnitude_nan h).mp good
  omega

def index (p : Precision) (distinguish : Bool) (v : Fields) :=
  if v.negative then signWeight p - magnitude p v - (if distinguish then 1 else 0)
  else signWeight p + magnitude p v

def key (p : Precision) (distinguish : Bool) (v : Fields) (sentinel : Nat) :=
  if nan p v then sentinel else index p distinguish v

theorem index_bound (h : Valid p v) (good : ¬nan p v) (distinct : Bool) :
    0 < index p distinct v ∧ index p distinct v < ceiling p := by
  have hi := margin h good
  rw [ceiling, double_width]
  unfold index
  cases distinct <;> cases v.negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

abbrev Earlier (p : Precision) (v w : Fields) :=
  Before (atFields p v) (atFields p w) ∨ Equal (atFields p v) (atFields p w) ∧ v.negative = true ∧ w.negative = false

private theorem index_lt (h : Valid p v) (t : Valid p w) :
    index p flag v < index p flag w ↔
      code p v < code p w ∨ flag = true ∧ code p v = code p w ∧ v.negative = true ∧ w.negative = false := by
  have small := magnitude_lt h
  have low := magnitude_lt t
  unfold index code signed
  cases flag <;> cases v.negative <;> cases w.negative <;> simp <;> omega

theorem ordinary_lt (h : Valid p v) (t : Valid p w) : index p false v < index p false w ↔ code p v < code p w := by
  simp [index_lt h t]

theorem extrema_lt (h : Valid p v) (t : Valid p w) (a : ¬nan p v) (b : ¬nan p w) :
    index p true v < index p true w ↔ Earlier p v w := by
  simp [index_lt h t, Earlier, before_iff h t a b, equal_iff h t a b]

/-- The generic queries and word arithmetic yield the concrete key constants. -/
theorem key_layout (p : Precision) (records : List Vive.Core.Record) :
    let sign := (signWeight p).toUInt64
    let fraction := p.fractionBits.toUInt64
    Vive.Core.TypeLayout.measure records (.fp p) .msbMask = .ok sign ∧
    Vive.Core.TypeLayout.measure records (.fp p) .fractionBits = .ok fraction ∧
    Vive.Core.TypeLayout.measure records (.fp p) .bitMask = .ok (ceiling p).toUInt64 ∧
    (sign - 1).toNat = signWeight p - 1 ∧
    (sign - (1 <<< fraction)).toNat = p.special * p.unit := by
  cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Ordinary comparisons reflect each masked magnitude about the sign bit.
    Both intermediate sums and differences fit in the Core word. -/
theorem word_key (h : Valid p v) (raw sign low infinity sentinel : UInt64)
    (x : raw.toNat = encoding p v) (s : sign.toNat = signWeight p)
    (k : low.toNat = signWeight p - 1) (i : infinity.toNat = p.special * p.unit) :
    let mag := raw &&& low
    (if infinity < mag then sentinel else if raw < sign then sign + mag else sign - mag).toNat =
      key p false v sentinel.toNat := by
  let mag := raw &&& low
  have small := magnitude_lt h
  have m : mag.toNat = magnitude p v := by
    rw [show mag = raw &&& low from rfl, UInt64.toNat_and, x, k, signWeight,
      Nat.and_two_pow_sub_one_eq_mod, ← signWeight, whole]
    cases v.negative <;> simp [Nat.mod_eq_of_lt small]
  have below : mag ≤ sign := UInt64.le_iff_toNat_le.mpr (by rw [m, s]; omega)
  have size : 2 * signWeight p ≤ 2^64 := by cases p <;> decide
  have fits : signWeight p + magnitude p v < 2^64 := by omega
  have negative : ¬ signWeight p + magnitude p v < signWeight p := by omega
  have unordered : infinity < mag ↔ nan p v := by
    rw [UInt64.lt_iff_toNat_lt, i, m]
    exact Floating.magnitude_nan h
  change (if infinity < mag then sentinel else if raw < sign then sign + mag else sign - mag).toNat = _
  simp only [key, unordered]
  split
  · rfl
  · simp only [UInt64.lt_iff_toNat_lt, x, whole, s, index]
    cases v.negative <;>
      simp [small, negative, UInt64.toNat_sub_of_le _ _ below, UInt64.toNat_add, s, m, Nat.mod_eq_of_lt fits]

theorem key_lt (h : Valid p v) (t : Valid p w) :
    key p false v (ceiling p) < key p false w 0 ↔ Before (atFields p v) (atFields p w) := by
  rw [less h t]
  by_cases b : nan p w
  · simp [key, b]
  have low := index_bound t b false
  by_cases a : nan p v
  · simp [key, a, b]
    omega
  · simp [key, a, b, ordinary_lt h t]

theorem key_le (h : Valid p v) (t : Valid p w) :
    key p false v (ceiling p) ≤ key p false w 0 ↔ AtMost (atFields p v) (atFields p w) := by
  have pos : 0 < ceiling p := by cases p <;> decide
  rw [le h t]
  by_cases a : nan p v
  · by_cases b : nan p w
    · simp [key, a, b]
      omega
    · have upper := index_bound t b false
      simp [key, a, b]
      omega
  · have lower := index_bound h a false
    by_cases b : nan p w
    · simp [key, a, b]
      omega
    · simp [key, a, b]
      have cmp := ordinary_lt t h
      omega

theorem key_eq (h : Valid p v) (t : Valid p w) :
    key p false v (ceiling p) = key p false w 0 ↔ Equal (atFields p v) (atFields p w) := by
  have tie (a b : Nat) : a = b ↔ a ≤ b ∧ ¬ a < b := by omega
  rw [tie, key_lt h t, key_le h t, less h t, le h t, same h t]
  by_cases a : nan p v <;> by_cases b : nan p w <;> simp [a, b] <;> omega

theorem code_eq (h : Valid p v) (t : Valid p w) : code p v = code p w ↔
    encoding p v = encoding p w ∨ magnitude p v = 0 ∧ magnitude p w = 0 := by
  have a := magnitude_lt h
  have b := magnitude_lt t
  rw [whole, whole]
  unfold code signed
  cases v.negative <;> cases w.negative <;> simp <;> omega

theorem pattern_eq (h : Valid p v) (t : Valid p w) : Equal (atFields p v) (atFields p w) ↔
    (encoding p v = encoding p w ∧ ¬nan p v) ∨ (magnitude p v = 0 ∧ magnitude p w = 0) := by
  have a : p.special * p.unit < magnitude p v ↔ nan p v := Floating.magnitude_nan h
  have b : p.special * p.unit < magnitude p w ↔ nan p w := Floating.magnitude_nan t
  have x := magnitude_lt h
  have y := magnitude_lt t
  rw [same h t, code_eq h t, whole, whole, ← a, ← b]
  cases v.negative <;> cases w.negative <;> simp <;> omega

end ViveProofs.Arithmetic.Order
