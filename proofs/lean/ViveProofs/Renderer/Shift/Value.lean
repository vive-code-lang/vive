-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.SignedShift
import ViveProofs.Arithmetic.Word.Evaluation
import ViveProofs.Renderer.Slots

/-! Mathematical value of a C signed shift and totality of its
    inlined expression for all parameter conversions. -/
namespace ViveProofs.Renderer.Shift
open Vive.Core Vive.Core.IR
open Vive.C.Scalar
open SignedShift (unsigned signed)
variable {w : WordWidth} {n m : Int} {k : Nat} {a b : UInt64} {get : Lookup} {hs : Helpers} {x y : Expr}

def distance (w : WordWidth) (amount : Int) := CType.u64.pattern amount % w.bits
def result (w : WordWidth) (x amount : Int) : Number :=
  ⟨signed w,(signed w).convert x >>> distance w amount⟩

local macro "widths " w:ident : tactic => `(tactic|
  (cases $w:ident <;> simp [unsigned,signed,CType.Fits,CType.lower,CType.upper,CType.convert,CType.bits,CType.signed,
    IntRep.bits,WordWidth.bits] at * <;> omega))

theorem reinterpret (w : WordWidth) (x : Int) :
    (signed w).convert ((unsigned w).convert x) = (signed w).convert x := by widths w

theorem distance_lt (w : WordWidth) (n : Int) : distance w n < w.bits :=
  Nat.mod_lt _ (by cases w <;> decide)

theorem small (h : k < w.bits) : CType.u32.Fits k ∧ CType.u64.Fits k := by widths w

theorem range (fit : t.Fits n) : CType.Fits t (n >>> k) := by
  have zero := fits_zero t
  by_cases pos : 0 ≤ n
  · exact ⟨Int.le_trans zero.1 (Int.le_shiftRight_of_nonneg pos),Int.le_trans (Int.shiftRight_le_of_nonneg pos) fit.2⟩
  · have neg : n ≤ 0 := by omega
    exact ⟨Int.le_trans fit.1 (Int.le_shiftRight_of_nonpos neg),Int.le_trans (Int.shiftRight_le_of_nonpos neg) zero.2⟩

theorem result_fit (w : WordWidth) (x y : Int) : (signed w).Fits (result w x y).val :=
  range (convert_range _ x)

private theorem masked (v : Nat) (w : WordWidth) : v &&& (w.bits-1) = v % w.bits := by
  cases w
  · exact Nat.and_two_pow_sub_one_eq_mod v 3
  · exact Nat.and_two_pow_sub_one_eq_mod v 4
  · exact Nat.and_two_pow_sub_one_eq_mod v 5
  · exact Nat.and_two_pow_sub_one_eq_mod v 6

private theorem mask (w : WordWidth) (n : Int) :
    binary .band (converted .u64 n) ⟨.int,(w.bits-1 : Nat)⟩ = some ⟨.u64,distance w n⟩ := by
  change some (converted .u64 (CType.u64.pattern (CType.u64.convert (CType.u64.convert n)) &&&
    CType.u64.pattern (CType.u64.convert (w.bits-1 : Nat)) : Nat)) = _
  have id : CType.u64.pattern (CType.u64.convert n) = CType.u64.pattern n := by
    change (CType.u64.convert (CType.u64.convert n)).toNat = (CType.u64.convert n).toNat
    rw [convert_id (convert_range ..)]
  have bits : CType.u64.pattern (CType.u64.convert (w.bits-1 : Nat)) = w.bits-1 := by cases w <;> decide
  rw [convert_id (convert_range ..),id,bits,masked]
  change some (converted .u64 (distance w n)) = _
  rw [converted,convert_id (small (distance_lt w n)).2]

theorem count (w : WordWidth) (h : y.eval get hs = some (converted .u64 m)) :
    (SignedShift.count w y).eval get hs = some ⟨.u32,distance w m⟩ := by
  have lit : (Expr.literal .int (w.bits-1 : Nat)).eval get hs = some ⟨.int,(w.bits-1 : Nat)⟩ := by
    cases w <;> rfl
  unfold SignedShift.count
  rw [Expr.eval,Expr.eval,h,lit]
  simp only [bind,Option.bind,pure]
  rw [mask]
  simp [converted,convert_id (small (distance_lt w m)).1]

theorem right (h : k < w.bits) (s : Bool) (n : Int) :
    binary .shr ⟨.fixed ⟨s,w⟩,n⟩ ⟨.u32,k⟩ = some ⟨(CType.fixed ⟨s,w⟩).promote,n >>> k⟩ := by
  have width := (bits_bound ⟨s,w⟩).2
  change w.bits ≤ _ at width
  change (if (0 : Int) ≤ k ∧ (k : Int) < (CType.fixed ⟨s,w⟩).promote.bits then some _ else none) = _
  rw [if_pos (by omega)]
  rfl

theorem call (w : WordWidth) (left : x.eval get hs = some ⟨t,n⟩) (amount : y.eval get hs = some ⟨u,m⟩) :
    (SignedShift.call w x y).eval get hs = some (result w n m) := by
  have v : (Expr.cast (signed w) (.cast (unsigned w) x)).eval get hs = some (converted (signed w) n) := by
    simp [Expr.eval,left,converted,reinterpret]
  have k := count w (y := Expr.cast .u64 y) (show (Expr.cast .u64 y).eval get hs = some (converted .u64 m) by simp [Expr.eval,amount])
  unfold SignedShift.call
  rw [Expr.eval,Expr.eval,v,k]
  simp only [bind,pure,Option.bind,converted]
  rw [right (distance_lt w m)]
  simp only [convert_id (range (convert_range ..))]
  rfl

theorem reference (w : WordWidth) (a b : UInt64) :
    converted .u64 (result w a.toNat b.toNat).val = ⟨.u64,((Bin.ashr w).eval a b).toNat⟩ := by
  have key := Arithmetic.Word.eval_eq (.ashr w) a b
  simp only [result,Int.shiftRight_eq_div_pow,distance,u64_pattern,intWord_nat,Int.natCast_pow]
  rw [converted,key]
  let r := (signed w).convert a.toNat / (2 : Int)^(b.toNat % w.bits)
  change Number.mk .u64 (r % 2^64) = Number.mk .u64 ((r % 2^64).toNat : Nat)
  congr 1
  omega

theorem word (w : WordWidth) (left : x.eval get hs = some ⟨t,a.toNat⟩) (amount : y.eval get hs = some ⟨u,b.toNat⟩) :
    (SignedShift.word w x y).eval get hs = some ⟨.u64,((Bin.ashr w).eval a b).toNat⟩ := by
  have v : (Expr.cast (unsigned w) x).eval get hs = some (converted (unsigned w) a.toNat) := by simp [Expr.eval,left]
  have equation := call w v amount
  unfold SignedShift.word
  rw [Expr.eval,equation]
  change some (converted .u64 ((signed w).convert ((unsigned w).convert a.toNat) >>> distance w b.toNat)) = _
  rw [reinterpret]
  exact congrArg some (reference w a b)

end ViveProofs.Renderer.Shift
