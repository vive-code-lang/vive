-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Guard
import ViveProofs.Renderer.Words.Width

/-! Values produced by the four intermediate assignments. The masked
    count is exact even when its source object is narrowed. -/
namespace ViveProofs.Renderer.Rotation.Intermediate
open Vive.Core.IR (WordWidth)
open Vive.C.Scalar (Expr Lookup)
open Vive.C.Scalar.Rotation (shifted int)
open Words.Width (kept)
open Unsigned (ty U Fits)
variable {g : Lookup} {x y : Expr} {a b : UInt64}

def width (trunc : Bool) : WordWidth := if trunc then .u32 else .u64

theorem rep (low : Bool) : ty (width low) = .fixed (Words.Width.rep low) := by cases low <;> rfl

theorem keep (low : Bool) (x : UInt64) : kept low x = x.toNat % 2^(width low).bits := by
  cases low
  · exact (Nat.mod_eq_of_lt x.toNat_lt).symm
  · exact UInt64.toNat_toUInt32 _

theorem count (val : U g y (width t) (kept t b)) :
    U g (.binary .band y (int 63)) (width t) (Setup.incoming b) := by
  have bound : Fits (width t) (kept t b) := by rw [keep]; exact Unsigned.mod_fits _ _
  have target : (ty (width t)).common .int = ty (width t) := by cases t <;> rfl
  have mask := Unsigned.band val (Counts.int_val 63 (by decide)) target bound (by cases t <;> decide)
  have div_ : 2^6 ∣ 2^(width t).bits := by cases t <;> decide
  rw [keep,show 63 = 2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ div_] at mask
  exact mask

theorem moved (src : U g x .u64 a.toNat) (cnt : U g y t (Setup.incoming b)) (left : Bool) :
    U g (shifted left x y) .u64 ((shift left).eval a b).toNat := by
  cases left
  · have result := Unsigned.shr (w := .u64) src cnt rfl (Setup.inc b)
    simpa [shifted,shift,Vive.Core.IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,Setup.incoming] using result
  · have result := Unsigned.shl (w := .u64) src cnt rfl (Setup.inc b)
    simpa [shifted,shift,Vive.Core.IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,Setup.incoming,Vive.Core.IR.WordWidth.bits] using result

theorem difference (cnt : U g y .u64 b.toNat) (w : WordWidth) :
    U g (.binary .sub (.literal .u64 w.bits) y) .u64 (size w-b).toNat := by
  have base : U g (.literal .u64 w.bits) .u64 (size w).toNat := by cases w <;> rfl
  exact (eval_binary _ base cnt).trans (Words.sub _ _)

def combine (s t : Bool) (a b : UInt64) := UInt64.ofNat (kept s a ||| kept t b)

private theorem fits (s t : Bool) (a : UInt64) : Fits (width (s && t)) (kept s a) := by
  cases s <;> cases t <;> first
    | exact a.toNat_lt
    | exact a.toUInt32.toNat_lt
    | exact Nat.lt_of_lt_of_le a.toUInt32.toNat_lt (by decide)

theorem combined (sx : U g x (width s) (kept s a)) (sy : U g y (width t) (kept t b)) :
    U g (.binary .bor x y) (width (s && t)) (combine s t a b).toNat := by
  have promotion : (ty (width s)).common (ty (width t)) = ty (width (s && t)) := by cases s <;> cases t <;> rfl
  have left := fits s t a
  have right := fits t s b
  rw [Bool.and_comm] at right
  have ok : kept s a ||| kept t b < 2^64 :=
    Nat.lt_of_lt_of_le (Nat.or_lt_two_pow left right) (by cases s <;> cases t <;> decide)
  change U g _ _ ((kept s a ||| kept t b)%2^64)
  rw [Nat.mod_eq_of_lt ok]
  exact Unsigned.bor sx sy promotion left right

theorem merged {small s t : Bool} (ok : small ∨ (¬ s ∧ ¬ t)) (a b : UInt64) :
    kept small (combine s t a b) = kept small (a ||| b) := by
  rcases ok with h|⟨x,y⟩
  · cases h
    cases s <;> cases t <;> simp [combine,kept,UInt64.toNat_toUInt32,UInt64.toNat_ofNat,UInt64.toNat_or,
      Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64),Nat.or_mod_two_pow]
  · have : s = false := Bool.eq_false_iff.mpr x
    have : t = false := Bool.eq_false_iff.mpr y
    subst s; subst t
    have eq : combine false false a b = (a ||| b) := by simp [combine,kept,←UInt64.toNat_or]
    rw [eq]

end ViveProofs.Renderer.Rotation.Intermediate
