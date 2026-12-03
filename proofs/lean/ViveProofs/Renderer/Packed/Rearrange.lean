-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Point

/-! Scalar shifts, pairwise narrowing and widening. Derive all
    source offsets from the current iteration, including the half
    selected by a pack and the zero field inserted by a widen. -/
namespace ViveProofs.Renderer.Packed
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed (load int expr ty distance sources pack spread widen offset)
open Arithmetic.Packed (term field field_lt)
variable {get : Lookup} {w : LaneWidth} {op : LaneOp} {a b i : Nat}

theorem count_lt (w : LaneWidth) (n : Nat) : n % w.bits < w.bits := Nat.mod_lt _ (byte w).1

theorem mask_eq (w : LaneWidth) (n : Nat) : n &&& (w.bits-1) = n%w.bits := by
  cases w
  · exact Nat.and_two_pow_sub_one_eq_mod n 3
  · exact Nat.and_two_pow_sub_one_eq_mod n 4
  · exact Nat.and_two_pow_sub_one_eq_mod n 5

theorem shift_count (w : LaneWidth) (rhs : U get (load "b") b) (ok : b < 2^64) :
    Val get (distance w) (ty w) (b%w.bits) := by
  have h := byte w
  have amt := band rhs (lit (n := w.bits-1) (by omega)) ok (by omega)
  rw [mask_eq] at amt
  have cast := narrow w amt
  have fit : Fits w (b%w.bits) := Nat.lt_of_lt_of_le (count_lt w b) (by cases w <;> decide)
  rw [Nat.mod_eq_of_lt fit] at cast
  exact cast

private theorem left (frame : Frame get (sources op) w a b i) (mode : sources op = .left) (hb : b < 2^64) :
    Produces get op w a b i := by
  have x := frame.x (by rw [mode]; decide)
  have dist := shift_count w frame.second hb
  have k := Nat.lt_of_lt_of_le (count_lt w b) (show w.bits ≤ 64 from by have := byte w; omega)
  cases op <;> try contradiction
  case sum => exact x
  case shl =>
    have val := convert w (shl x dist k)
    rw [low] at val
    exact val
  case shr =>
    exact retain (shr x dist k) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (field_lt ..))

private theorem spread_value (raw : Raw get a b i) (valid : i < size w) (ha : a < 2^64)
    (count : Val get (spread w start) .u32 (j*w.bits)) (fit : j*w.bits < 64) :
    U get (truncateExpr w (widen w start)) (if i%2=0 then part w a j else 0) := by
  have idx := indices raw.index valid
  have value := shr raw.first count fit
  have shifted : a/2^(j*w.bits) < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha
  have branch := choose_if idx.2.1 (lit (n := 0) (by decide)) value
  have typed : CType.int.common .u64 = .u64 := rfl
  rw [typed] at branch
  by_cases even : i%2 = 0
  · simp only [even,Int.natCast_zero,ne_eq,not_true_eq_false,↓reduceIte,exact64 shifted] at branch
    rw [if_pos even]
    exact convert w branch
  · have nz : (↑(i%2) : Int) ≠ 0 := by omega
    rw [if_pos nz] at branch
    rw [if_neg even]
    exact retain (n := 0) (by simpa [widen,U,Val,convert_id (fits_zero .u64)] using branch) (Nat.two_pow_pos _)

private theorem paired_value (raw : Raw get a b i) (valid : i < size w) (ha : a < 2^64) (hb : b < 2^64) :
    Produces get .pack w a b i := by
  obtain ⟨_,_,_,_,first,count⟩ := indices raw.index valid
  have val := select first raw.first raw.second ha hb
  have packed := convert w (shr val count (limits valid).2.2)
  change U get (truncateExpr w (pack w)) _ at packed
  change U get (truncateExpr w (pack w)) (if i < half w then part w a (2*i) else part w b (2*(i-half w)))
  simp only [decide_eq_true_eq,pair,paired valid] at packed
  by_cases left : i < half w <;> simp only [left,↓reduceIte] at * <;> exact packed

private theorem direct (raw : Raw get a b i) (mode : sources op = .raw)
    (valid : i < size w) (ha : a < 2^64) (hb : b < 2^64) : Produces get op w a b i := by
  have idx := indices raw.index valid
  cases op <;> try contradiction
  case pack => exact paired_value raw valid ha hb
  case splat =>
    have got := retain (w := w) (narrow w raw.first) (Nat.mod_lt _ (Nat.two_pow_pos _))
    change U get (emitted .splat w) (a % base w) at got
    simpa [Produces,term,field] using got
  case widenLo => exact spread_value raw valid ha idx.2.2.1 (limits valid).1
  case widenHi => exact spread_value raw valid ha idx.2.2.2.1 (limits valid).2.1

theorem expression (frame : Frame get (sources op) w a b i)
    (valid : i < size w) (ha : a < 2^64) (hb : b < 2^64) : Produces get op w a b i := by
  cases h : sources op with
  | both => exact point frame h
  | left => exact left frame h hb
  | raw => exact direct frame.toRaw h valid ha hb

end ViveProofs.Renderer.Packed
