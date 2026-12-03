-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Ratio
import ViveProofs.Text.Natural

/-!
# Values and decimal widths of literal digit runs

The value of an unseparated run is its base-ten fold from zero.
Appending k digits to n gives an integer in the half-open range
[n × 10ᵏ, (n+1) × 10ᵏ). Leading zeros preserve the value. After
removing them the nonempty remainder witnesses the exact width
needed by the literal conversion's decimal-order shortcuts.
`toNat` connects the digit fold to the standard string decoder.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Text (Digit Natural decimalStep)

variable {ds : List Char}

abbrev Digits (ds : List Char) := ∀ c ∈ ds, Digit c

def number (ds : List Char) := ds.foldl decimalStep 0

def significant (ds : List Char) := ds.dropWhile (· == '0')

theorem Digits.head (h : Digits (d :: ds)) : Digit d := h d (by simp)
theorem Digits.tail (h : Digits (d :: ds)) : Digits ds := fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem Digits.append (h : Digits a) (t : Digits b) : Digits (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with a|b
  · exact h _ a
  · exact t _ b

theorem step_bound (h : Digit d) (n : Nat) : 10*n ≤ decimalStep n d ∧ decimalStep n d < 10*(n+1) := by
  change 48 ≤ d.toNat ∧ d.toNat ≤ 57 at h
  change 10*n ≤ n*10+(d.toNat-48) ∧ n*10+(d.toNat-48) < 10*(n+1)
  omega

theorem fold_range (h : Digits ds) (n : Nat) :
    n*10^ds.length ≤ ds.foldl decimalStep n ∧ ds.foldl decimalStep n < (n+1)*10^ds.length := by
  induction ds generalizing n with
  | nil => simp
  | cons c ds ih =>
    obtain ⟨low, high⟩ := ih h.tail (decimalStep n c)
    obtain ⟨a, b⟩ := step_bound h.head n
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have lift (x : Nat) : x * (10^ds.length * 10) = (10*x) * 10^ds.length := by ac_rfl
    rw [lift, lift]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ a) low, Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right _ b)⟩

theorem leading_span (h : Digits (d :: ds)) (nonzero : d ≠ '0') : Span (d::ds).length (number (d::ds)) := by
  have bound := h.head
  change 48 ≤ d.toNat ∧ d.toNat ≤ 57 at bound
  have diff : d.toNat ≠ 48 := fun e => nonzero (Char.ext (UInt32.toNat_inj.mp e))
  have pos : 1 ≤ decimalStep 0 d := by change 1 ≤ 0*10+(d.toNat-48); omega
  obtain ⟨low, _⟩ := fold_range h.tail (decimalStep 0 d)
  have high := (fold_range h 0).2
  refine ⟨by simp, ?_, by simpa [number] using high⟩
  change 10^ds.length ≤ ds.foldl decimalStep (decimalStep 0 d)
  have prev := Nat.mul_le_mul_right (10^ds.length) pos
  omega

theorem number_significant (ds : List Char) : number (significant ds) = number ds := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    cases eq : c == '0' with
    | false => simp [significant, List.dropWhile, eq]
    | true =>
      have e := eq_of_beq eq
      subst c
      simp only [significant, List.dropWhile, beq_self_eq_true, ↓reduceIte]
      exact ih

theorem Digits.significant (h : Digits ds) : Digits (significant ds) := by
  induction ds with
  | nil => exact h
  | cons c ds ih =>
    unfold Decimal.significant
    rw [List.dropWhile]
    split
    · exact ih h.tail
    · exact h

theorem significant_span (h : Digits ds) (nz : significant ds ≠ []) : Span (significant ds).length (number ds) := by
  rw [← number_significant ds]
  induction ds with
  | nil => contradiction
  | cons c ds ih =>
    by_cases e : c = '0'
    · have eq : significant (c::ds) = significant ds := by simp [significant, List.dropWhile, e]
      rw [eq] at nz ⊢
      exact ih h.tail nz
    · have eq : significant (c::ds) = c::ds := List.dropWhile_cons_of_neg (mt beq_iff_eq.mp e)
      rw [eq]
      exact leading_span h e

theorem toNat (h : Digits ds) (nonempty : ds ≠ []) : (String.mk ds).toNat! = number ds := by
  have parsed : (String.mk ds).toNat? = some (number ds) := (Text.toNat_iff _).mpr ⟨nonempty,h,rfl⟩
  have valid := (Text.isNat_iff (String.mk ds)).mpr ⟨nonempty,h⟩
  rw [String.toNat!, if_pos valid]
  exact Option.some.inj (by simpa only [String.toNat?, if_pos valid] using parsed)

end ViveProofs.Arithmetic.Floating.Decimal
