-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.FromInteger
import ViveProofs.Arithmetic.Conversion.Range
import ViveProofs.Arithmetic.Floating.Signed
import ViveProofs.Arithmetic.Floating.Arithmetic

/-! Both source paths round the integer decoded from the input's
    declared C width. The signed path rounds its unsigned magnitude
    once and restores the sign, including at the minimum i64 value. -/
namespace ViveProofs.Arithmetic.Conversion.FromInteger

open Vive.Core
open Vive.Compiler.Correspondence.Conversion
open Vive.Compiler.Correspondence.Conversion.FromInteger
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.SignedWord (integer integer_eq)
open Vive.IEEE (Precision Raw pack ofWord negate)
open Arithmetic.Floating (IntegerBits pack_spec Rounded signed_select_spec ofWord_spec)

def nearest (p : Precision) (n : Int) := pack p (decide (n < 0)) n.natAbs 1 0

theorem rounded (p : Precision) (n : Int) : IntegerBits p n (nearest p n) := pack_spec _ _ _ _ _ Nat.zero_lt_one

def stored (p : Precision) (bits : Bool) (x : Raw p) : Reference.Value :=
  if bits then .word x.toNat.toUInt64 else .fp p x

private theorem eval_result (v) (p) (bits : Bool) (e) :
    (result p bits e).eval v = some (stored p bits (e.eval v p)) := by cases bits <;> rfl

theorem decoded (r : IntRep) (u : UInt64) : InRange r (r.decode u) := by rw [decode_eq]; exact represent_range ..

private theorem input_bits (d : IntDomain) :
    (source d).eval v = intWord (d.rep.decode (v 0)) := by
  unfold source
  rw [widen_eval]
  split
  · rename_i byte
    cases beq_iff_eq.mp byte
    change intWord (IntDomain.octet.rep.decode (intWord (IntDomain.octet.rep.decode (v 0)))) = _
    rw [decode_exact _ _ (decoded _ _)]
  · rfl

private theorem wide (fit : InRange r n) : InRange ⟨r.signed,.u64⟩ n := by
  have limits : (IntRep.mk r.signed .u64).lower ≤ r.lower ∧ r.upper ≤ (IntRep.mk r.signed .u64).upper := by
    obtain ⟨s,w⟩ := r
    cases s <;> cases w <;> decide
  exact ⟨Int.le_trans limits.1 fit.1,Int.le_trans fit.2 limits.2⟩

private theorem unsigned (fit : InRange IntDomain.word.rep n) (value : x.eval v = intWord n) :
    (result p bits (.ofWord x)).eval v = some (stored p bits (nearest p n)) := by
  rw [eval_result,FloatTerm.eval,value]
  have bounds : 0 ≤ n ∧ n < 2^64 := by
    change 0 ≤ n ∧ n ≤ 2^64-1 at fit
    omega
  have nn : n = ((intWord n).toNat : Int) := by rw [encode_nat]; omega
  have law := ofWord_spec p (intWord n)
  have exact_ : IntegerBits p n (ofWord p (intWord n)) := by
    unfold IntegerBits
    have eq : n.natAbs = (intWord n).toNat := by omega
    simpa [show ¬n < 0 by omega,eq] using law
  rw [Rounded.unique exact_ Nat.zero_lt_one (rounded p n)]

private theorem signed (fit : InRange signed64.rep n) (value : x.eval v = intWord n) :
    (signedTree p bits x).eval v = some (stored p bits (nearest p n)) := by
  have eq : integer (intWord n) = n := by
    change -(2^63) ≤ n ∧ n ≤ 2^63-1 at fit
    rw [integer_eq,encode_nat]
    split <;> omega
  have exact_ := signed_select_spec p (intWord n)
  rw [eq] at exact_
  have law := Rounded.unique exact_ Nat.zero_lt_one (rounded p n)
  rw [←law]
  simp only [signedTree,Tree.eval,eval_result,FloatTerm.eval,Term.eval,value,Test.holds,Test.ofCmp,
    IR.Bin.eval,IR.Cmp.edge,IR.WordRelation.holds,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt]
  split <;> simp_all

theorem tree_eval (d : IntDomain) (ok : d.contains (d.rep.decode (v 0))) :
    (tree p d bits generic).eval v = some (stored p bits (nearest p (d.rep.decode (v 0)))) := by
  let n := d.rep.decode (v 0)
  have fit := decoded d.rep (v 0)
  have bound := wide fit
  have hx := input_bits (v := v) d
  cases sign : d.rep.signed
  · rw [sign] at bound
    have guard : (castTest d.rep .word (source d)).holds v := (castTest_exact fit hx).mpr bound
    have branch : ¬(Test.ofCmp .eq (.lit 0) (.lit 1)).holds v := by change ¬ (0:Nat) = 1; decide
    cases generic <;>
      simpa only [tree,sign,Bool.false_and,Bool.false_eq_true,↓reduceIte,Tree.eval,if_neg branch,if_pos guard]
        using unsigned (p := p) (bits := bits) bound hx
  · rw [sign] at bound
    have guard : (castTest d.rep signed64 (source d)).holds v := (castTest_exact fit hx).mpr bound
    have branch : (Test.ofCmp .eq (.lit 1) (.lit 1)).holds v := rfl
    have negative := signed (p := p) (bits := bits) bound hx
    cases generic
    · by_cases neg : d.lo < 0
      · simpa [tree,sign,neg] using negative
      · have positive : InRange IntDomain.word.rep n := by
          change -(2^63) ≤ n ∧ n ≤ 2^63 - 1 at bound
          change 0 ≤ n ∧ n ≤ 2^64-1
          change d.contains n at ok
          simp only [IntDomain.contains,Bool.and_eq_true,decide_eq_true_eq] at ok
          omega
        simpa [tree,sign,neg] using unsigned (p := p) (bits := bits) positive hx
    · simpa only [tree,sign,↓reduceIte,Tree.eval,if_pos branch,if_pos guard] using negative

end ViveProofs.Arithmetic.Conversion.FromInteger
