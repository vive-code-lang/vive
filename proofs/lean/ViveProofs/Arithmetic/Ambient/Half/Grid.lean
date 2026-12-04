-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Grid
import ViveProofs.Arithmetic.Binary16.Narrow

/-!
# Directed rounding onto the binary16 grid

For a finite input with significand n, each destination grid step
contains d = 2^places source units. The coefficient is selected by
the nearest-even, floor or ceiling interval for n/d. The grid uses
the source binade or the fixed subnormal spacing 2⁻²⁴. Overflow
saturates to the largest finite magnitude when the chosen direction
rounds toward smaller magnitude. In other directions it yields
signed infinity. An infinity input preserves its sign in every mode.
The canonical numerical representative of a NaN is a quiet NaN.
-/

namespace ViveProofs.Arithmetic.Ambient.Half

open Vive.IEEE (Precision)
open Floating (Fields)
open Binary16 (firstNormal lastNormal trim places quantized infinity)
open ViveProofs.Arithmetic.Half (quietFields)

variable {p : Precision} {v : Fields} {dir : Direction}

def count (p : Precision) (dir : Direction) (v : Fields) :=
  coefficient (Floating.significand p v) (2^places p v) dir

abbrev Selected (p : Precision) (dir : Direction) (v : Fields) (q : Nat) :=
  Cell (Floating.significand p v) (2^places p v) q dir

theorem selection (p : Precision) (dir : Direction) (v : Fields) : Selected p dir v (count p dir v) :=
  coefficient_spec (Nat.two_pow_pos _) dir

theorem count_nearest (p : Precision) (v : Fields) : count p .nearest v = Binary16.rounded p v :=
  Cell.unique (selection ..) (Nat.two_pow_pos _) (Binary16.rounded_spec p v)

theorem count_le (h : Floating.Valid p v) (dir : Direction) : count p dir v ≤ 2048 := by
  have hi := Binary16.sig_bound h
  have exp : trim p ≤ places p v := Nat.le_add_right ..
  have power := Nat.pow_le_pow_right (n := 2) (by decide) exp
  have unit := Binary16.unit_eq p
  exact (selection p dir v).le (Nat.two_pow_pos _) (by omega)

def largest (neg : Bool) : Fields := ⟨neg,30,1023⟩

def clipped (dir : Direction) (v : Fields) :=
  if dir = .floor ∧ v.exponent = 31 then largest v.negative else v

theorem clipped_valid (h : Binary16.valid v) (dir : Direction) : Binary16.valid (clipped dir v) := by
  unfold clipped
  split
  · exact ⟨by change 30 ≤ 31; decide, by change 1023 < 1024; decide⟩
  · exact h

def rounded (p : Precision) (dir : Direction) (v : Fields) :=
  if v.exponent = p.special then
    if v.fraction = 0 then infinity v.negative else quietFields .binary16
  else if lastNormal p < v.exponent then clipped dir (infinity v.negative)
  else clipped dir (quantized p v (count p dir v))

inductive Narrows (p : Precision) (dir : Direction) (v : Fields) : Fields → Prop where
  | grid (low : v.exponent ≤ lastNormal p) (cell : Selected p dir v q) :
      Narrows p dir v (clipped dir (quantized p v q))
  | overflow (high : lastNormal p < v.exponent) (finite : v.exponent < p.special) :
      Narrows p dir v (clipped dir (infinity v.negative))
  | inf (exception : v.exponent = p.special) (whole : v.fraction = 0) :
      Narrows p dir v (infinity v.negative)
  | nan (exception : v.exponent = p.special) (payload : v.fraction ≠ 0) :
      Narrows p dir v (quietFields .binary16)

theorem Narrows.unique (a : Narrows p dir v x) (b : Narrows p dir v y) : x = y := by
  have limit := Binary16.last_lt p
  cases a <;> cases b <;> first | rfl | omega | skip
  rename_i q _ lo t _ hi
  rw [Cell.unique lo (Nat.two_pow_pos _) hi]

theorem rounded_valid (h : Floating.Valid p v) (dir : Direction) : Binary16.valid (rounded p dir v) := by
  have inf : Binary16.valid (infinity v.negative) := ⟨Nat.le_refl _,by change 0 < 1024; decide⟩
  unfold rounded
  split
  · split <;> first | exact inf | exact ViveProofs.Arithmetic.Half.quiet_valid _
  split
  · exact clipped_valid inf dir
  apply clipped_valid
  change v.exponent-firstNormal p + count p dir v / 1024 ≤ 31 ∧ count p dir v % 1024 < 1024
  have bound := count_le h dir
  have last := Binary16.last_eq p
  omega

theorem rounded_spec (h : Floating.Valid p v) (dir : Direction) : Narrows p dir v (rounded p dir v) := by
  have finite := h.1
  unfold rounded
  split
  · split
    · exact .inf (by assumption) (by assumption)
    · exact .nan (by assumption) (by assumption)
  split
  · exact .overflow (by assumption) (by omega)
  · exact .grid (by omega) (selection ..)

def narrow (p : Precision) (dir : Direction) (x : Vive.IEEE.Raw p) :=
  ViveProofs.Arithmetic.Half.encode .binary16 (rounded p dir (Floating.unpack p x))

theorem fields (x : Vive.IEEE.Raw p) (dir : Direction) :
    Binary16.fields (narrow p dir x) = rounded p dir (Floating.unpack p x) :=
  ViveProofs.Arithmetic.Half.unpack_encode (rounded_valid (Floating.unpack_valid ..) dir)

theorem narrow_spec (x : Vive.IEEE.Raw p) (dir : Direction) :
    Narrows p dir (Floating.unpack p x) (Binary16.fields (narrow p dir x)) := by
  rw [fields]
  exact rounded_spec (Floating.unpack_valid ..) dir

theorem narrow_iff (x : Vive.IEEE.Raw p) (dir : Direction) (r : Binary16.Raw) :
    narrow p dir x = r ↔ Narrows p dir (Floating.unpack p x) (Binary16.fields r) := by
  constructor
  · rintro rfl; exact narrow_spec ..
  intro h
  have eq := (narrow_spec x dir).unique h
  have h := congrArg (ViveProofs.Arithmetic.Half.encode .binary16) eq
  simpa [Binary16.fields,ViveProofs.Arithmetic.Half.encode_unpack] using h

theorem nearest (x : Vive.IEEE.Raw p) : narrow p .nearest x = Binary16.narrow p false x := by
  have less := Binary16.last_lt p
  unfold narrow Binary16.narrow
  let v := Floating.unpack p x
  change ViveProofs.Arithmetic.Half.encode .binary16 (rounded p .nearest v) = ViveProofs.Arithmetic.Half.encode .binary16 (Binary16.target p false v)
  by_cases special : v.exponent = p.special
  · by_cases nan : v.fraction = 0 <;> simp [rounded,Binary16.target,Binary16.bad,Binary16.nanFields,special,nan,less]
  · simp [rounded,Binary16.target,Binary16.bad,special,clipped,count_nearest]

end ViveProofs.Arithmetic.Ambient.Half
