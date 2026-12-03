-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord.Division
import Vive.Compiler.Correspondence.Word
import Vive.Core.IR.Comparison

/-! Signed operators act on mathematical integers. Ordinary arithmetic
    requires an exactly representable result. Division truncates toward
    zero and arithmetic right shift rounds toward negative infinity. -/
namespace Vive.Compiler.Correspondence.SignedWord
open Core.IR

def checked (n : Int) : Option UInt64 := if fits n then some (encode n) else none

def calculate (token : String) (x y : UInt64) : Option UInt64 :=
  let a := integer x
  let b := integer y
  match token with
  | "+" => checked (a+b)
  | "-" => checked (a-b)
  | "*" => checked (a*b)
  | "/" => if b = 0 then none else checked (a.tdiv b)
  | "%" => if b = 0 then none else checked (a.tmod b)
  | "<<" => if y.toNat < 64 then checked (a * 2^y.toNat) else none
  | ">>" => if y.toNat < 64 then some (encode (a / 2^y.toNat)) else none
  | _ => Word.applyWord token false x y

theorem checked_iff : checked x = some r ↔ integer r = x := by
  constructor
  · intro h
    unfold checked at h
    split at h
    · cases h; exact integer_encode (by assumption)
    · cases h
  · rintro rfl; simp [checked,fits_integer]

theorem quotient_iff : calculate "/" x y = some q ↔ integer y ≠ 0 ∧ integer q = (integer x).tdiv (integer y) := by
  by_cases h : integer y = 0 <;> simp [calculate,h,checked_iff]

theorem remainder_iff : calculate "%" x y = some r ↔ integer y ≠ 0 ∧ integer r = (integer x).tmod (integer y) := by
  by_cases h : integer y = 0 <;> simp [calculate,h,checked_iff]

theorem quotient_refuses : calculate "/" x y = none ↔ integer y = 0 ∨ (integer x = -(2^63) ∧ integer y = -1) := by
  by_cases h : integer y = 0 <;> simp [calculate,h,checked,quotient_exception]

theorem remainder_refuses : calculate "%" x y = none ↔ integer y = 0 := by
  by_cases h : integer y = 0 <;> simp [calculate,h,checked,remainder_fits]

/-- The mathematical quotient determines the remainder even when
    that quotient exceeds the signed word's range. -/
theorem remainder_identity (returns : calculate "%" x y = some r) :
    integer r + integer y * (integer x).tdiv (integer y) = integer x ∧
      (0 ≤ integer x → 0 ≤ integer r ∧ integer r < (integer y).natAbs) ∧
      (integer x ≤ 0 → -(integer y).natAbs < integer r ∧ integer r ≤ 0) := by
  obtain ⟨nz,eq⟩ := remainder_iff.mp returns
  rw [eq]
  exact ⟨Int.tmod_add_tdiv ..,fun h => ((Int.tdiv_tmod_unique h nz).mp ⟨rfl,rfl⟩).2,
    fun h => ((Int.tdiv_tmod_unique' h nz).mp ⟨rfl,rfl⟩).2⟩

theorem negate_fits (x : UInt64) : x ≠ sign ↔ fits (integer 0 - integer x) := by
  have := x.toNat_lt
  have z : integer 0 = 0 := by decide
  have b : sign.toNat = 2^63 := rfl
  simp only [z,integer_eq x,fits,ne_eq,←UInt64.toNat_inj,b]
  split <;> omega

def holds (r : WordRelation) (x y : Int) :=
  match r with
  | .less => x < y | .atMost => x ≤ y
  | .greater => x > y | .atLeast => x ≥ y
  | .equal => x = y | .different => x ≠ y

instance : Decidable (holds r a b) := by cases r <;> unfold holds <;> infer_instance

def operand (r : WordRelation) (x : UInt64) :=
  match r with
  | .equal | .different => x
  | _ => bias x

theorem integer_inj : integer x = integer y ↔ x.toNat = y.toNat := by
  constructor
  · intro eq
    have : x = y := by simpa using congrArg encode eq
    rw [this]
  · intro eq; rw [UInt64.toNat_inj.mp eq]

theorem relation (r : WordRelation) (x y : UInt64) :
    holds r (integer x) (integer y) ↔ r.holds (operand r x).toNat (operand r y).toNat := by
  have a := bias_value x
  have b := bias_value y
  cases r <;> simp only [operand,holds,WordRelation.holds,ne_eq,integer_inj] <;> omega

end Vive.Compiler.Correspondence.SignedWord
