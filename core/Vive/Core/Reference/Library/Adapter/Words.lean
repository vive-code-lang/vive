-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Segment
import Vive.Core.IR.Integer.Encoding
import Vive.Core.Reference.Library.Order.Key

namespace Vive.Core.Reference.Library.Adapter.Words

abbrev code (fn : IntFn) (hi := IntDomain.word.hi) (signed := false) :=
  IntOp.mk fn ⟨signed,.u64⟩ ⟨IntDomain.word.rep,0,hi⟩

private theorem encode (w : UInt64) : IntDomain.word.rep.canonical w = w := IntRep.encode_decode64 false w

def relation : IR.Cmp → IntFn | .eq => .eq | .le => .le | .lt => .lt

private theorem decode (s : Bool) (w : UInt64) : (IntRep.mk s .u64).decode w = Order.decode s w := by
  cases s
  · exact IntDomain.decode_word w
  · exact IntRep.decode_i64 w

def bias (s : Bool) : IR.Cmp → Bool | .eq => false | _ => s

theorem compare (s : Bool) (f : IR.Cmp) (x y : UInt64) :
    (code (relation f) (signed := s)).eval x y =
      some (if f.eval (Order.key (bias s f) x) (Order.key (bias s f) y) then 1 else 0) := by
  have raw (w : UInt64) : Order.key false w = w := rfl
  cases f <;> simp only [code,relation,IntOp.eval,IntFn.checked,Bool.false_and,Bool.false_eq_true,
    ↓reduceIte,encode,decode,IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq,bias,raw,Order.lower,
    Order.atMost,←Order.inject s] <;> split <;> rfl

private theorem unsignedRep : IntRep.mk false .u64 = IntDomain.word.rep := rfl

theorem band (x y : UInt64) : (code .band).eval x y = some (IR.Bin.band.eval x y) := by
  simp only [code,unsignedRep,IntOp.eval,encode,IR.Bin.eval]

theorem bor (x y : UInt64) : (code .bor).eval x y = some (IR.Bin.bor.eval x y) := by
  simp only [code,unsignedRep,IntOp.eval,encode,IR.Bin.eval]

theorem cast (x y : UInt64) (hi : Int) (h : 0 ≤ hi ∧ hi < 2^64) :
    (code .cast hi).eval x y = if IR.Cmp.le.eval x hi.toNat.toUInt64 then some x else none := by
  have fit : hi.toNat < 2^64 := by omega
  have accepted : (code .cast hi).dst.contains (IntDomain.word.rep.decode x) =
      IR.Cmp.le.eval x hi.toNat.toUInt64 := by
    apply Bool.eq_iff_iff.mpr
    simp only [code,IntDomain.contains,IntDomain.decode_word,Bool.and_eq_true,IR.Cmp.eval,decide_eq_true_eq,
      UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' fit]
    omega
  simp only [code] at accepted
  simp only [code,unsignedRep,IntOp.eval,IntFn.checked,Bool.true_and,accepted,encode]
  cases IR.Cmp.le.eval x hi.toNat.toUInt64 <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]

private theorem store (n : Nat) (fit : n < 2^64) : (⟨IntDomain.word.rep,0,IntDomain.word.hi⟩ : IntDomain).contains (n:Int) := by
  change (decide (0 ≤ (n:Int)) && decide ((n:Int) ≤ 18446744073709551615)) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq];omega

private theorem natural (n : Nat) : intWord n = n.toUInt64 := by
  have m := intWord_mod n
  apply UInt64.toNat_inj.mp
  change _ = n % 2^64
  omega

private theorem scale (y : UInt64) (h : y.toNat < 64) :
    IntegerBounds.pow2 (y.toNat % IntDomain.word.rep.bits) = (2^y.toNat : Nat) := by
  change (2:Int)^(y.toNat%64) = _
  rw [Nat.mod_eq_of_lt h, Int.natCast_pow];rfl

private theorem amount (y : UInt64) (h : y.toNat < 64) : y%64=y :=
  UInt64.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mpr h)

theorem right (x y : UInt64) (h : y.toNat < 64) :
    (code .shiftR).eval x y = some (IR.Bin.shr.eval x y) := by
  have fits : x.toNat / 2^y.toNat < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.toNat_lt
  have accepted := store _ fits
  have ok : ¬ y.toNat ≥ IntDomain.word.rep.bits := Nat.not_le.mpr h
  simp only [code,unsignedRep,IntOp.eval,IntFn.checked,Bool.true_and,decide_eq_true_eq,if_neg ok,IntDomain.decode_word,
    scale y h,←Int.ofNat_ediv,accepted,encode,natural,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  apply congrArg some
  apply UInt64.toNat_inj.mp
  simp [IR.Bin.eval,amount y h,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt h,
    UInt64.toNat_ofNat_of_lt' fits]

theorem left (x y : UInt64) (h : y.toNat < 64) (bound : x ≤ 18446744073709551615 >>> y) :
    (code .shiftL).eval x y = some (IR.Bin.shl.eval x y) := by
  have le := UInt64.le_iff_toNat_le.mp bound
  rw [UInt64.toNat_shiftRight,Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow] at le
  have n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp le
  change x.toNat * 2^y.toNat ≤ 18446744073709551615 at n
  have fits : x.toNat * 2^y.toNat < 2^64 := by omega
  have accepted := store _ fits
  have ok : ¬ y.toNat ≥ IntDomain.word.rep.bits := Nat.not_le.mpr h
  simp only [code,unsignedRep,IntOp.eval,IntFn.checked,Bool.true_and,decide_eq_true_eq,if_neg ok,IntDomain.decode_word,
    scale y h,←Int.natCast_mul,accepted,encode,natural,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  apply congrArg some
  apply UInt64.toNat_inj.mp
  simp [IR.Bin.eval,amount y h,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt h]

/-- Both checked unsigned addition tests choose the same success or refusal. -/
theorem checkedAdd (x y k : UInt64) (guard : k = IR.Bin.add.eval x y ∨ k = 18446744073709551615-y) :
    (code .add).eval x y = if IR.Cmp.le.eval x k then some (IR.Bin.add.eval x y) else none := by
  have fits : (code .add).dst.contains (↑(x.toNat+y.toNat) : Int) = IR.Cmp.le.eval x k := by
    apply Bool.eq_iff_iff.mpr
    change (decide (0 ≤ (↑(x.toNat+y.toNat) : Int)) &&
      decide ((↑(x.toNat+y.toNat) : Int) ≤ 18446744073709551615)) = true ↔ decide (x ≤ k) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le]
    have a := x.toNat_lt
    have b := y.toNat_lt
    rcases guard with rfl | rfl
    · rw [IR.Bin.eval,UInt64.toNat_add]; omega
    · have upper : y ≤ 18446744073709551615 := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt_succ b)
      rw [UInt64.toNat_sub_of_le _ _ upper]
      have top : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
      omega
  simp only [code] at fits
  simp only [code,unsignedRep,IntOp.eval,IntFn.checked,Bool.true_and,IntDomain.decode_word,←Int.natCast_add,fits,encode,natural,IR.Bin.eval]
  cases IR.Cmp.le.eval x k <;> simp

/-- An unsigned difference is representable exactly when the operands are in descending order. -/
theorem checkedSub (x y : UInt64) :
    (code .sub).eval x y = if IR.Cmp.le.eval y x then some (IR.Bin.sub.eval x y) else none := by
  have fits : (code .sub).dst.contains ((x.toNat:Int)-y.toNat) = IR.Cmp.le.eval y x := by
    apply Bool.eq_iff_iff.mpr
    have upper := x.toNat_lt
    simp only [code,IntDomain.contains,IR.Cmp.eval,Bool.and_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le]
    change 0 ≤ (x.toNat:Int)-y.toNat ∧ (x.toNat:Int)-y.toNat ≤ 18446744073709551615 ↔ _
    omega
  have diff : intWord ((x.toNat:Int)-y.toNat) = x-y := by
    apply UInt64.toNat_inj.mp
    have h := intWord_mod ((x.toNat:Int)-y.toNat)
    have a := x.toNat_lt
    have b := y.toNat_lt
    rw [UInt64.toNat_sub];omega
  simp only [code] at fits
  simp only [code,unsignedRep,IntOp.eval,IntFn.checked,Bool.true_and,IntDomain.decode_word,fits,encode,diff,IR.Bin.eval]
  cases IR.Cmp.le.eval y x <;> simp

end Vive.Core.Reference.Library.Adapter.Words
