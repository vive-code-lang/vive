-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Rounding
import ViveProofs.Arithmetic.Floating.ExactGrid
import ViveProofs.Arithmetic.Conversion.Word
import ViveProofs.Arithmetic.Conversion.Library
import Vive.Compiler.Correspondence.SignedWord.Representation

/-!
# Integer to binary32 with an explicit rounding mode

The checked word worker normalizes a nonzero magnitude before
rounding its high 24 bits. The proof uses the same four mathematical
rounding cells as the IEEE model. The program does not sample a
floating-point environment.
-/

namespace ViveProofs.Arithmetic.IntegerToF32

open Vive.Compiler.Correspondence.SignedWord (integer integer_eq)
open ViveProofs.Arithmetic.Ambient (Mode Direction coefficient modeDirection round)

def code : Mode → UInt64
  | .nearest => 0 | .toZero => 1 | .upward => 2 | .downward => 3

structure Input where
  raw : UInt64
  signed : Bool
  mode : Mode

def Input.args (x : Input) := #v[x.raw, if x.signed then 1 else 0, code x.mode]
def Input.number (x : Input) : Int := if x.signed then integer x.raw else x.raw.toNat
def Input.negative (x : Input) := decide (x.number < 0)

def Input.bits (x : Input) :=
  round .binary32 (modeDirection x.mode x.negative) x.negative x.number.natAbs 1 0

section Grid
open Vive.IEEE Floating Ambient

private theorem scale_coefficient (dir : Direction) (n d : Nat) (hc : 0 < c) :
    coefficient (n*c) (d*c) dir = coefficient n d dir := by
  cases dir <;> simp [coefficient,nearestEven,Nat.mul_div_mul_right _ _ hc,Nat.mul_mod_mul_right,
    ← Nat.mul_assoc,Nat.mul_lt_mul_right hc,Nat.mul_right_cancel_iff hc,Nat.mul_eq_zero,Nat.ne_of_gt hc]

private def normalized (n : Nat) := n * 2^(63 - n.log2)

private theorem normalized_bounds (nz : n ≠ 0) (fit : n < 2^64) :
    2^63 ≤ normalized n ∧ normalized n < 2^64 := by
  have limit := (Nat.log2_lt nz).mpr fit
  have low := Nat.mul_le_mul_right (2^(63 - n.log2)) (Nat.log2_self_le nz)
  have high := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos (63 - n.log2))
  rw [← Nat.pow_add, show n.log2 + (63-n.log2) = 63 by omega] at low
  rw [← Nat.pow_add, show n.log2+1 + (63-n.log2) = 64 by omega] at high
  exact ⟨low,high⟩

/-- Left alignment changes neither the value nor its rounding cell. -/
private theorem aligned (nz : n ≠ 0) (fit : n < 2^64) (dir : Direction) :
    scaled dir n 1 (gridShift .binary32 0 n.log2) = coefficient (normalized n) (2^40) dir := by
  have limit := (Nat.log2_lt nz).mpr fit
  let k := min 40 (63 - n.log2)
  let t := (23:Int) - n.log2
  have first : t.toNat + k = 63 - n.log2 := by dsimp [t,k]; omega
  have last : (-t).toNat + k = 40 := by dsimp [t,k]; omega
  have shift : gridShift .binary32 0 n.log2 = t := by unfold gridShift t; change 0 - (n.log2:Int) + 23 = _; omega
  rw [shift,scaled,Nat.one_mul,← scale_coefficient dir (n * _) _ (Nat.two_pow_pos k),
    Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,first,last]
  rfl

/-- The leading bit accounts for one unit of the exponent field.
    Rounding up to the next power of two carries through the addition. -/
private theorem packed (nz : n ≠ 0) (fit : n < 2^64) (dir : Direction) (s : Bool) :
    (round .binary32 dir s n 1 0).toNat = (if s then 2^31 else 0) +
      (126+n.log2)*2^23 + coefficient (normalized n) (2^40) dir := by
  have limit := (Nat.log2_lt nz).mpr fit
  have binade : exponent .binary32 n 1 0 = (n.log2:Int) := by
    unfold exponent
    rw [(logRatio_iff (by omega) Nat.zero_lt_one).mpr (nat_binade (by omega))]
    change max (-126) ((n.log2:Int) + 0) = _; omega
  let q := coefficient (normalized n) (2^40) dir
  have cell : Cell (normalized n) (2^40) q dir := coefficient_spec (by decide) dir
  obtain ⟨lo,hi⟩ := normalized_bounds nz fit
  have l : 2^23 ≤ q := cell.ge (by decide) lo
  have h : q ≤ 2^24 := cell.le (by decide) (Nat.le_of_lt hi)
  rw [round,if_neg nz,candidate,binade,aligned nz fit]
  change (emit .binary32 dir (fields .binary32 s (n.log2:Int) q)).toNat =
    (if s then 2^31 else 0) + (126+n.log2)*2^23 + q
  simp only [fields,show Precision.binary32.bias = 127 from rfl,show Precision.binary32.unit = 2^23 from rfl]
  split <;> try omega
  split <;> try omega
  split <;> simp only [emit,clip,show Precision.binary32.special = 255 from rfl] <;> split <;> try omega
  all_goals simp only [encode,encoding,signWeight,show Precision.binary32.width = 32 from rfl,
    show Precision.binary32.unit = 2^23 from rfl,BitVec.toNat_ofNat]
  all_goals split <;> omega

end Grid

open Vive.Compiler.Correspondence.Conversion (Tree Schema inputs)
open Vive.Compiler.Correspondence.Lexical (Test Term Inputs)
open Conversion.Scaling (natural minus plus times divide mask join)

private def sign := Term.bin .band (.bin .shr (.input 0) (.lit 63)) (.input 1)
private def mag (negative : Bool) : Term :=
  if negative then .bin .sub (.lit 0) (.input 0) else .input 0

private def fixed (m : Term) := Term.bin .shl m (.count .high m)
private def high (m : Term) := Term.bin .shr (fixed m) (.lit 40)
private def low (m : Term) := Term.bin .band (fixed m) (.lit 0xffffffffff)
private def midpoint := Term.bin .shl (.lit 1) (.lit 39)
private def bit (q : Term) := Term.bin .band (.bin .shr q (.lit 0)) (.lit 1)

private def packedTerm (m : Term) (carry : UInt64) :=
  let exponent := Term.bin .shl (.bin .sub (.lit 189) (.count .high m)) (.lit 23)
  Term.bin .bor (.bin .shl sign (.lit 31)) (.bin .add (.bin .add exponent (high m)) (.lit carry))

private def rounded (m : Term) (away : UInt64) : Tree :=
  let up := Tree.accept (.word (packedTerm m 1))
  let down := Tree.accept (.word (packedTerm m 0))
  let mode := Term.input 2
  .branch (Test.ofCmp .eq mode (.lit 0))
    (.branch (Test.ofCmp .lt midpoint (low m)) up
      (.branch (Test.ofCmp .eq (low m) midpoint)
        (.branch (Test.ofCmp .eq (bit (high m)) (.lit 0)) down up) down))
    (.branch (Test.ofCmp .eq (low m) (.lit 0)) down
      (.branch (Test.ofCmp .eq mode (.lit away)) up down))

private def nonnegative := Test.ofCmp .eq sign (.lit 0)
private def fits := Test.ofCmp .le (.lit 1) (.bin .shr (.lit 0xffffffffffffffff) (.lit 39))

private def convert (m : Term) : Tree :=
  .branch (Test.ofCmp .eq m (.lit 0)) (.accept (.word (.lit 0)))
    (.branch fits (.branch nonnegative (rounded m 2) (rounded m 3)) .reject)

def schema : Schema 3 :=
  ⟨.word, .word, .branch nonnegative (convert (mag false)) (convert (mag true))⟩

variable {v : Inputs} {m : Term}

private theorem normalize (h : natural v m = n) (nz : n ≠ 0) :
    natural v (.count .high m) = 63 - n.log2 ∧
    natural v (high m) = normalized n / 2^40 ∧
    natural v (low m) = normalized n % 2^40 := by
  have fit : n < 2^64 := h ▸ (m.eval v).toNat_lt
  have zeros : natural v (.count .high m) = 63 - n.log2 := by
    have ne : m.eval v ≠ 0 := by intro e; simp [natural,e] at h; omega
    change (Vive.BitEnd.high.count (m.eval v)).toNat = _
    unfold natural at h
    simp [Vive.BitEnd.count,ne,h]
    omega
  have aligned : natural v (fixed m) = normalized n :=
    times h zeros (by omega) (normalized_bounds nz fit).2
  exact ⟨zeros, divide aligned rfl (by decide), by rw [low, mask (n := 40) rfl,aligned]⟩

private theorem packed_eval (hs : natural v sign = s) (small : s ≤ 1) (hm : natural v m = n)
    (nz : n ≠ 0) (carry : UInt64) (tiny : carry.toNat ≤ 1) :
    natural v (packedTerm m carry) =
      s*2^31 + (126+n.log2)*2^23 + normalized n / 2^40 + carry.toNat := by
  have fit : n < 2^64 := hm ▸ (m.eval v).toNat_lt
  have limit := (Nat.log2_lt nz).mpr fit
  have bound := (normalized_bounds nz fit).2
  obtain ⟨zeros,kept,_⟩ := normalize hm nz
  have bias : natural v (.bin .sub (.lit 189) (.count .high m)) = 126+n.log2 := by
    rw [minus (a := 189) rfl zeros (by omega)]
    omega
  have exp := times bias (y := .lit 23) (b := 23) rfl (by decide) (by omega)
  have both := plus exp kept (by omega)
  have mag := plus both (y := .lit carry) (b := carry.toNat) rfl (by omega)
  have top := times hs (y := .lit 31) (b := 31) rfl (by decide) (by omega)
  have raw := join (n := 31) top mag (by omega) (by omega)
  unfold packedTerm
  rw [raw]
  omega

private theorem bit_eval (q : Term) : natural v (bit q) = natural v q % 2 := by
  rw [bit, mask (n := 1) rfl, divide (x := q) (y := .lit 0) rfl (b := 0) rfl (by decide)]
  simp

private def increment (mode : Mode) (negative : Bool) (x : Nat) : Bool :=
  if mode = .nearest then
    2^39 < x % 2^40 || (x % 2^40 == 2^39 && x / 2^40 % 2 != 0)
  else x % 2^40 != 0 && modeDirection mode negative == .ceil

private theorem coefficient_eq (x : Nat) (mode : Mode) (s : Bool) :
    coefficient x (2^40) (modeDirection mode s) =
      x / 2^40 + if increment mode s x then 1 else 0 := by
  cases mode <;> cases s <;> simp [coefficient,increment,modeDirection,Vive.IEEE.nearestEven]
  all_goals split <;> (try split) <;> omega

private theorem eq_test (x y : Term) :
    (Test.ofCmp .eq x y).holds v ↔ natural v x = natural v y := Iff.rfl
private theorem lt_test (x y : Term) :
    (Test.ofCmp .lt x y).holds v ↔ natural v x < natural v y := Iff.rfl
private theorem literal (w : UInt64) : natural v (.lit w) = w.toNat := rfl
private theorem half : natural v midpoint = 2^39 := by
  exact times (a := 1) rfl (b := 39) rfl (by decide) (by decide)

private theorem rounded_choice (hm : natural v m = n) (nz : n ≠ 0)
    (mode : Mode) (s : Bool) (hc : natural v (.input 2) = (code mode).toNat) :
    (rounded m (if s then 3 else 2)).eval v =
      (Tree.accept (.word (packedTerm m (if increment mode s (normalized n) then 1 else 0)))).eval v := by
  obtain ⟨_,u,r⟩ := normalize hm nz
  simp only [rounded,Tree.eval,eq_test,lt_test,hc,half,bit_eval,r,u,literal]
  cases mode <;> cases s <;> simp [code,increment,modeDirection]
  all_goals repeat' split <;> try rfl
  all_goals omega

private theorem midpoint_fits : fits.holds v := by
  change 1 ≤ natural v (.bin .shr (.lit 0xffffffffffffffff) (.lit 39))
  rw [divide (a := 0xffffffffffffffff) rfl (b := 39) rfl (by decide)]
  decide

private theorem positive_bit {s : Bool} (hs : natural v sign = if s then 1 else 0) :
    nonnegative.holds v ↔ s = false := by cases s <;> simp [nonnegative,eq_test,hs,literal]

private theorem converted (s : Bool) (mode : Mode) (hs : natural v sign = if s then 1 else 0)
    (hm : natural v m = n) (zero : n = 0 → s = false) (hc : natural v (.input 2) = (code mode).toNat) :
    ∃ w, (convert m).eval v = some (.word w) ∧
      w.toNat = (round .binary32 (modeDirection mode s) s n 1 0).toNat := by
  by_cases nz : n = 0
  · have := zero nz; subst s
    refine ⟨0, ?_, ?_⟩
    · simp [convert,Tree.eval,eq_test,hm,nz,literal]; rfl
    · rw [nz,round,if_pos rfl]; rfl
  have branch : (convert m).eval v = (rounded m (if s then 3 else 2)).eval v := by
    simp [convert,Tree.eval,eq_test,hm,literal,nz,midpoint_fits,positive_bit hs]
    cases s <;> rfl
  rw [branch,rounded_choice hm nz mode s hc]
  let c : UInt64 := if increment mode s (normalized n) then 1 else 0
  refine ⟨(packedTerm m c).eval v, rfl, ?_⟩
  have tiny : c.toNat ≤ 1 := by unfold c; split <;> decide
  change natural v (packedTerm m c) = _
  rw [packed_eval hs (by split <;> decide) hm nz c tiny,packed nz (hm ▸ (m.eval v).toNat_lt),coefficient_eq]
  cases s <;> simp [c,Nat.add_assoc] <;> split <;> rfl

private abbrev env (x : Input) := inputs (Conversion.words x.args)

private theorem unpack (x : Input) :
    natural (env x) sign = (if x.negative then 1 else 0) ∧
    natural (env x) (mag x.negative) = x.number.natAbs := by
  let v := env x
  have top : natural v (.bin .shr (.input 0) (.lit 63)) = x.raw.toNat / 2^63 :=
    divide rfl rfl (by decide)
  have raw : natural v (.input 0) = x.raw.toNat := rfl
  have mask : natural v sign = x.raw.toNat / 2^63 &&& (if x.signed then 1 else 0) := by
    change ((_ &&& (if x.signed then 1 else 0)) : UInt64).toNat = _
    rw [UInt64.toNat_and]
    change natural v (.bin .shr (.input 0) (.lit 63)) &&& _ = _
    rw [top]
    cases x.signed <;> rfl
  have inverse : natural v (.bin .sub (.lit 0) (.input 0)) = (2^64-x.raw.toNat) % 2^64 := by
    change (0-x.raw).toNat = _
    rw [UInt64.toNat_sub]; rfl
  have limit := x.raw.toNat_lt
  change natural v sign = _ ∧ natural v (mag x.negative) = _
  rw [mask]
  simp only [Input.negative,Input.number,integer_eq,mag,decide_eq_true_eq]
  by_cases signed : x.signed = true
  · simp only [signed,↓reduceIte,Nat.and_one_is_mod]
    split <;> split <;> simp only [raw,inverse] <;> omega
  · simp [signed,raw,show ¬(x.raw.toNat:Int) < 0 by omega]

theorem law : Conversion.Law schema Input.args (fun x => x.bits.toNat) := by
  refine ⟨rfl,rfl,?_⟩
  intro x
  obtain ⟨hs,hm⟩ := unpack x
  have zero : x.number.natAbs = 0 → x.negative = false := by simp [Input.negative]; omega
  have used := converted x.negative x.mode hs hm zero rfl
  change ∃ w, schema.tree.eval (env x) = some (.word w) ∧ w.toNat = x.bits.toNat
  have selected : schema.tree.eval (env x) = (convert (mag x.negative)).eval (env x) := by
    simp only [schema,Tree.eval,positive_bit hs]
    cases x.negative <;> rfl
  rw [selected]
  exact used

end ViveProofs.Arithmetic.IntegerToF32
