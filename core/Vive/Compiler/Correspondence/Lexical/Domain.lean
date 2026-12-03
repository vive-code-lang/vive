-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord.Representation
import Vive.Surface.Types

/-! The scalar carrier is a word. Each nominal interval compares the
    mathematical integer denoted by its carrier with its declared
    bounds. Signed endpoints are stored in biased order. Conversion
    preserves the mathematical value wherever the target admits it. -/
namespace Vive.Compiler.Correspondence.Lexical
open SignedWord (fits)

structure Domain where
  lo : UInt64
  hi : UInt64
  signed : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Domain

def word : Domain := ⟨0,UInt64.ofNat (2^64-1),false⟩
def boolean : Domain := ⟨0,1,false⟩
def nonnegative : Domain := ⟨0,UInt64.ofNat (2^63-1),false⟩

def unsigned (d : Surface.NumericDomain) := 0 ≤ d.lower ∧ d.lower ≤ d.upper ∧ d.upper < 2^64
instance : Decidable (unsigned d) := by unfold unsigned; infer_instance

def int64 (d : Surface.NumericDomain) := d.lower < 0 ∧ -(2^63) ≤ d.lower ∧ d.lower ≤ d.upper ∧ d.upper < 2^63
instance : Decidable (int64 d) := by unfold int64; infer_instance

def of (d : Surface.NumericDomain) : Domain :=
  if d.lower < 0 then ⟨SignedWord.bound d.lower,SignedWord.bound d.upper,true⟩
  else ⟨d.lower.toNat.toUInt64,d.upper.toNat.toUInt64,false⟩

def read (types : Surface.TypeEnv) (ty : Surface.Ty) : Except String Domain := do
  if ty == .rawWord then return .word
  if ty == .named "Bool" then return .boolean
  let some dom := types.domain ty | throw s!"expected a scalar, found {ty.spelling}"
  if unsigned dom ∨ int64 dom then return .of dom
  throw s!"domain exceeds the word carrier: {ty.spelling}"

def number (signed : Bool) (x : UInt64) : Int := if signed then SignedWord.integer x else x.toNat
def value (d : Domain) := number d.signed
def offset (d : Domain) : Int := if d.signed then 2^63 else 0
def lower (d : Domain) := (d.lo.toNat : Int) - d.offset
def upper (d : Domain) := (d.hi.toNat : Int) - d.offset

def contains (d : Domain) (w : UInt64) := d.lower ≤ d.value w ∧ d.value w ≤ d.upper
instance : Decidable (contains d w) := by unfold contains; infer_instance

def carrier (d : Domain) (w : UInt64) := if d.signed then SignedWord.bias w else w

theorem between (d : Domain) (w : UInt64) :
    contains d w ↔ d.lo ≤ d.carrier w ∧ d.carrier w ≤ d.hi := by
  have := SignedWord.bias_value w
  cases h : d.signed <;> simp [contains,lower,upper,offset,value,number,carrier,h,UInt64.le_iff_toNat_le]; omega

theorem contains_iff (d : Surface.NumericDomain) (h : unsigned d) :
    (of d).contains w ↔ d.lower ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ d.upper := by
  unfold unsigned at h
  have pos : ¬d.lower < 0 := by omega
  rw [between]
  simp only [of,if_neg pos,carrier,Bool.false_eq_true,↓reduceIte,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
  omega

theorem signed_contains (d : Surface.NumericDomain) (h : int64 d) :
    (of d).contains w ↔ d.lower ≤ SignedWord.integer w ∧ SignedWord.integer w ≤ d.upper := by
  unfold int64 at h
  rw [between]; simp only [of,if_pos h.1,carrier,↓reduceIte]
  exact SignedWord.in_range w (by unfold fits; omega) (by unfold fits; omega)

@[simp] theorem contains_word (w : UInt64) : word.contains w := by
  rw [between]
  simp [word,carrier,UInt64.le_iff_toNat_le]
  have := w.toNat_lt; omega

/-- Crossing signedness is permitted when both decodings coincide.
    Equivalently, test the source integer against the destination bounds. -/
theorem converts (d : Domain) (source : Bool) (x : UInt64) :
    (d.contains x ∧ (source = d.signed ∨ nonnegative.contains x)) ↔
    (d.lower ≤ number source x ∧ number source x ≤ d.upper) := by
  have size := x.toNat_lt
  have min_ := d.lo.toNat_lt
  have max_ := d.hi.toNat_lt
  cases source <;> cases h : d.signed <;>
    simp [h,nonnegative,contains,number,value,lower,upper,offset,SignedWord.integer_eq] <;> split <;> omega

end Domain

end Vive.Compiler.Correspondence.Lexical
