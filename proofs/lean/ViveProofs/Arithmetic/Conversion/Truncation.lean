-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Truncation
import ViveProofs.Arithmetic.Conversion.Effect
import ViveProofs.Arithmetic.Conversion.Input

/-! Formula for either the concrete constants or the type queries of
a specialized float parameter. The accepted leaves and checked
refusals come from the original graph. -/
namespace ViveProofs.Arithmetic.Conversion.Truncation
open Vive.Core
open Vive.IEEE (Raw Precision)
open Arithmetic.Floating.Truncation (sign limit exponent unsigned valueBits positive negative convert conversion_exact)
open Vive.Compiler.Correspondence.Conversion
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Arithmetic.Conversion (unary cast_value cast_branch)
open Reference (integerValue)

private def finish (neg : Bool) (d : IntDomain) (x : Term) :=
  Tree.branch (castTest ⟨neg,.u64⟩ d x) (.accept (castResult d x)) .reject

private theorem finished (valid : Representable d) (neg : Bool) (x : Term) :
    (finish neg d x).eval v = ((IntOp.mk .cast ⟨neg,.u64⟩ d).eval (x.eval v) 0).map (integerValue d) := by
  rw [cast_branch _ valid rfl]
  simp only [finish,Tree.eval,cast_value]
  split <;> rfl

private def branch (d : IntDomain) (raw sign frac low pad last : Term) : Tree :=
  let mag := Term.bin .band raw low
  let exponent := Term.bin .shr mag frac
  let shift := Term.bin .sub last exponent
  let aligned := Term.bin .bor (.bin .shl mag pad) (.lit 0x8000000000000000)
  let n := Term.bin .shr aligned shift
  let minus := Tree.branch (.ofCmp .le n (.lit 0x8000000000000000)) (finish true d (.bin .sub (.lit 0) n)) .reject
  let signed := Tree.branch (.ofCmp .lt raw sign) (finish false d n) minus
  let whole := Tree.branch (.ofCmp .lt shift (.lit 64)) signed (finish false d (.lit 0))
  .branch (.ofCmp .le exponent last) whole .reject

private def encoding (p : Precision) :=
  match p with
  | .binary32 => Term.bin .band (.input 0) (.lit 0xffffffff)
  | .binary64 => Term.input 0

def tree (p : Precision) (d : IntDomain) (generic : Bool) : Tree :=
  let s := Term.lit (sign p)
  let frac := Term.lit p.fractionBits.toUInt64
  let low := if generic then Term.bin .sub s (.lit 1) else .lit (sign p - 1)
  let pad := if generic then Term.bin .sub (.lit 63) frac else .lit (63-p.fractionBits).toUInt64
  let last := if generic then Term.bin .add (.lit p.bias.toNat.toUInt64) (.lit 63) else .lit (limit p)
  branch d (encoding p) s frac low pad last

private theorem enc (p : Precision) (x : Raw p) : (encoding p).eval (inputs (unary (.fp p x))) = x.toNat.toUInt64 := by
  cases p with
  | binary64 => rfl
  | binary32 =>
    change x.toNat.toUInt64 &&& 0xffffffff = x.toNat.toUInt64
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change x.toNat % 2^64 % 2^32 = x.toNat % 2^64
    have h : x.toNat < 2^32 := x.isLt
    omega

private theorem shr (x y : UInt64) : x >>> (y%64) = x >>> y := by
  apply UInt64.toNat_inj.mp
  simp

private theorem shl (x y : UInt64) : x <<< (y%64) = x <<< y := by
  apply UInt64.toNat_inj.mp
  simp

private theorem mapped (h : Prop) [Decidable h] (x y : Option UInt64) :
    ((if h then x else y).map (integerValue d)) =
      if h then x.map (integerValue d) else y.map (integerValue d) := by split <;> rfl

private theorem flips (a b : UInt64) (x y : Option Reference.Value) :
    (if a < b then x else y) = if b ≤ a then y else x := by
  simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  split <;> split <;> first | rfl | omega

private theorem computes (valid : Representable d) (x : Raw p) {raw top frac low pad last : Term}
    (source : raw.eval v = x.toNat.toUInt64) (sgn : top.eval v = sign p)
    (mask : low.eval v = sign p-1) (width : frac.eval v = p.fractionBits.toUInt64)
    (shift : pad.eval v = (63-p.fractionBits).toUInt64) (maxexp : last.eval v = limit p) :
    (branch d raw top frac low pad last).eval v = (convert p x d).map (integerValue d) := by
  simp only [branch,Tree.eval,Test.holds_cmp,IR.Cmp.eval,decide_eq_true_eq,finished valid,Term.eval,
    IR.Bin.eval,source,sgn,mask,width,shift,maxexp,shr,shl]
  simp only [convert,exponent,unsigned,valueBits,positive,negative,
    mapped,show Option.map (integerValue d) none = none from rfl]
  rw [flips (limit p)]

def truncated (p : Precision) (d : IntDomain) (x : Raw p) :=
  (((Vive.IEEE.Ambient.integral (Vive.IEEE.decode p x)).bind (Arithmetic.checked d)).map intWord).map (integerValue d)

theorem tree_eval (valid : Representable d) (p : Precision) (x : Raw p) (generic : Bool) :
    (tree p d generic).eval (inputs (unary (.fp p x))) = truncated p d x := by
  rw [truncated,←conversion_exact _ x valid,tree]
  refine computes valid x (enc ..) rfl ?_ rfl ?_ ?_
  all_goals cases generic <;> cases p <;> try rfl
  all_goals simp [Term.eval,IR.Bin.eval,Precision.fractionBits]

def schema (p : Precision) (ty : Ty) (d : IntDomain) (generic : Bool) : Schema :=
  ⟨.fp p,ty,tree p d generic⟩

end ViveProofs.Arithmetic.Conversion.Truncation
