-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Environment
import ViveProofs.Arithmetic.Packed.Mean

/-! Operations whose scalar loop reads both source digits. Saturation
    tests the headroom, and each mean uses a bitwise decomposition of
    the full sum. The dot product contributes a full-width product. -/
namespace ViveProofs.Renderer.Packed
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed (load int limit expr reduces sources)
open Arithmetic.Packed (term field_lt term_lt)
variable {w : LaneWidth} {get : Lookup} {op : LaneOp} {a b i : Nat} {x y : Expr}

def emitted (op : LaneOp) (w : LaneWidth) :=
  if reduces op then expr op w else truncateExpr w (expr op w)

abbrev Produces (get : Lookup) (op : LaneOp) (w : LaneWidth) (a b i : Nat) :=
  U get (emitted op w) (term op w.bits a b i)

private theorem limit_val (w : LaneWidth) : ∃ t, Val get (limit w) t (base w - 1) ∧ t.common .u64 = .u64 := by
  cases w <;> first | exact ⟨.int,rfl,rfl⟩ | exact ⟨.u32,rfl,rfl⟩

private theorem sum_fit (ha : Fits w a) (hb : Fits w b) : a+b < 2^64 := by
  have := small ha
  have := small hb
  omega

private theorem add_sat (x : U get (load "x") a) (y : U get (load "y") b) (ha : Fits w a) (hb : Fits w b) :
    U get (expr .addSat w) (min (base w-1) (a+b)) := by
  obtain ⟨_,lim,ty⟩ := limit_val (get := get) w
  have cap : base w-1 < 2^64 := big (w := w) (by have := Nat.two_pow_pos w.bits; unfold Fits base; omega)
  have space := subtract lim x (by unfold Fits at ha; omega) cap ty
  have test := less space y (by omega) (big hb)
  have fit := sum_fit ha hb
  have total := plus x y
  rw [Nat.mod_eq_of_lt fit] at total
  have val := select test lim total cap fit ty
  have eq : (if decide (base w - 1 - a < b) then base w-1 else a+b) = min (base w-1) (a+b) := by
    unfold Fits at ha
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [eq] at val
  exact val

private theorem sub_sat (x : U get (load "x") a) (y : U get (load "y") b) (ha : Fits w a) (hb : Fits w b) :
    U get (expr .subSat w) (a-b) := by
  have sa := big ha
  have test := less x y sa (big hb)
  have diff := minus x y (big hb)
  have val := select test (lit (n := 0) (by decide)) diff (by decide) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have eq : (if decide (a < b) then 0 else (2^64+a-b)%2^64) = a-b := by
    simp only [decide_eq_true_eq]; split <;> omega
  rw [eq] at val
  exact val

private theorem extremes (x : U get (load "x") a) (y : U get (load "y") b) (ha : a < 2^64) (hb : b < 2^64) :
    U get (expr .min w) (min a b) ∧ U get (expr .max w) (max a b) := by
  have test := less x y ha hb
  have lo := select test x y ha hb
  have hi := select test y x hb ha
  have min_ : (if decide (a<b) then a else b) = min a b := by simp only [decide_eq_true_eq]; split <;> omega
  have max_ : (if decide (a<b) then b else a) = max a b := by simp only [decide_eq_true_eq]; split <;> omega
  rw [min_] at lo
  rw [max_] at hi
  exact ⟨lo,hi⟩

private theorem means (x : U get (load "x") a) (y : U get (load "y") b) (ha : a < 2^64) (hb : b < 2^64) :
    U get (expr .avg w) ((a+b)/2) ∧ U get (expr .avgUp w) ((a+b+1)/2) := by
  have mid := shr (xor x y ha hb) (lit (n := 1) (by decide)) (by decide)
  simp only [Nat.pow_one] at mid
  have down := plus (band x y ha hb) mid
  have lower : (a+b)/2 < 2^64 := by omega
  rw [Arithmetic.Packed.mean_floor,Nat.mod_eq_of_lt lower] at down
  have bit := Arithmetic.Packed.decompose a b
  have up := subtract (bor x y ha hb) mid (by omega) (Nat.or_lt_two_pow ha hb)
  rw [Arithmetic.Packed.mean_ceil] at up
  exact ⟨down,up⟩

private theorem wrap_sub (w : LaneWidth) (hb : Fits w b) :
    (2^64+a-b) % base w = (base w+a-b) % base w := by
  cases w <;> simp [base,Fits,LaneWidth.bits] at * <;> omega

theorem point (frame : Frame get (sources op) w a b i) (both : sources op = .both) :
    Produces get op w a b i := by
  have x := frame.x (by rw [both]; decide)
  have y := frame.y both
  have hx : Fits w (part w a i) := field_lt ..
  have hy : Fits w (part w b i) := field_lt ..
  have l := big hx
  have r := big hy
  obtain ⟨lo,hi⟩ := extremes (w := w) x y l r
  have mul := times x y
  rw [Nat.mod_eq_of_lt (product hx hy)] at mul
  have fits (f : LaneOp) (h : Arithmetic.Packed.reduces f = false) : Fits w (term f w.bits a b i) := term_lt h ..
  cases op <;> try contradiction
  case add =>
    have value := convert w (plus x y)
    rw [low] at value
    exact value
  case sub =>
    have value := convert w (minus x y r)
    rw [low,wrap_sub w hy] at value
    exact value
  case mul => exact convert w mul
  case dot => exact mul
  case addSat => exact retain (add_sat x y hx hy) (fits .addSat rfl)
  case subSat => exact retain (sub_sat x y hx hy) (fits .subSat rfl)
  case min => exact retain lo (fits .min rfl)
  case max => exact retain hi (fits .max rfl)
  case absdiff =>
    have diff := subtract hi lo (by omega) (by omega)
    exact retain diff (fits .absdiff rfl)
  case avg => exact retain (means (w := w) x y l r).1 (fits .avg rfl)
  case avgUp => exact retain (means (w := w) x y l r).2 (fits .avgUp rfl)

end ViveProofs.Renderer.Packed
