-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Meaning

/-! Arithmetic endpoints for unsigned operations whose result fits
    in a machine word. -/
namespace Vive.Core.SSA.WordFacts
variable {x y : UInt64} {a b : Known}

def largest : UInt64 := 0xffffffffffffffff

theorem no_carry {x y : UInt64} (ok : x ≤ largest-y) : x.toNat+y.toNat < 2^64 := by
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_sub,show largest.toNat = 2^64-1 from rfl] at ok
  have := y.toNat_lt
  omega

theorem added (p : Matches a x) (q : Matches b y) (ok : a.high ≤ largest - b.high) :
    Matches (interval (a.low+b.low) (a.high+b.high)) (x+y) := by
  have sum := no_carry ok
  obtain ⟨pl,ph,_⟩ := p
  obtain ⟨ql,qh,_⟩ := q
  apply within <;> simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add] at * <;> omega

theorem subtracted (p : Matches a x) (q : Matches b y) (ok : b.high ≤ a.low) :
    Matches (interval (a.low-b.high) (a.high-b.low)) (x-y) := by
  obtain ⟨pl,ph,_⟩ := p
  obtain ⟨ql,qh,_⟩ := q
  have bound := a.high.toNat_lt
  apply within <;> simp only [UInt64.le_iff_toNat_le,UInt64.toNat_sub] at * <;> omega

theorem product (p : Matches a x) (q : Matches b y) :
    a.low.toNat*b.low.toNat ≤ x.toNat*y.toNat ∧ x.toNat*y.toNat ≤ a.high.toNat*b.high.toNat :=
  ⟨Nat.mul_le_mul p.lower q.lower,Nat.mul_le_mul p.upper q.upper⟩

theorem multiplied (p : Matches a x) (q : Matches b y) (ok : a.high.toNat*b.high.toNat < 2^64) :
    Matches (interval (a.low*b.low) (a.high*b.high)) (x*y) := by
  obtain ⟨l,h⟩ := product p q
  have ok_ := Nat.lt_of_le_of_lt h ok
  have lo := Nat.lt_of_le_of_lt l ok_
  apply within <;> simp only [UInt64.le_iff_toNat_le,UInt64.toNat_mul,Nat.mod_eq_of_lt ok,
    Nat.mod_eq_of_lt ok_,Nat.mod_eq_of_lt lo] <;> assumption

theorem div_mono {x₁ x₂ d : Nat} (le : x₁ ≤ x₂) (pos : 0 < d) : x₁ / d ≤ x₂ / d :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self x₁ d) le)

private theorem high_nat (x y : UInt64) : (IR.Bin.eval .mulHi x y).toNat = x.toNat*y.toNat/2^64 := by
  have lt : x.toNat*y.toNat < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_lt x.toNat_lt y.toNat_lt
  rw [IR.Bin.eval,UInt64.toNat_ofNat',Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)]

theorem high_product (p : Matches a x) (q : Matches b y) :
    Matches (interval (IR.Bin.eval .mulHi a.low b.low) (IR.Bin.eval .mulHi a.high b.high)) (IR.Bin.eval .mulHi x y) := by
  obtain ⟨lo,hi⟩ := product p q
  apply within <;> simp only [UInt64.le_iff_toNat_le,high_nat] <;> apply div_mono (by assumption) (by decide)

end Vive.Core.SSA.WordFacts
