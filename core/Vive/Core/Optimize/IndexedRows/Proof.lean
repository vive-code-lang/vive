-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.IndexedRows.Arithmetic

namespace Vive.Core.IndexedRows
open IR (Arg Bin)

theorem addWord (a b : Bound) (x y : UInt64)
    (hx : x.toNat ≤ a.limit row) (hy : y.toNat ≤ b.limit row) :
    (x+y).toNat ≤ (a.add b).limit row := by
  rw [UInt64.toNat_add]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  simpa [Bound.limit, Bound.add, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using Nat.add_le_add hx hy

theorem scaleWord (b : Bound) (x k : UInt64) (hx : x.toNat ≤ b.limit row) :
    (x*k).toNat ≤ (b.scale k.toNat).limit row := by
  rw [UInt64.toNat_mul]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  simpa [Bound.limit, Bound.scale, Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right k.toNat hx

theorem shiftWord (b : Bound) (x k : UInt64) (hx : x.toNat ≤ b.limit row) :
    ((.shl : Bin).eval x k).toNat ≤ (b.scale (2^(k.toNat%64))).limit row := by
  simp only [IR.Bin.eval, UInt64.toNat_shiftLeft, UInt64.toNat_mod, UInt64.reduceToNat,
    Nat.mod_mod, Nat.shiftLeft_eq]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  simpa [Bound.limit, Bound.scale, Nat.add_mul, Nat.mul_assoc] using
    Nat.mul_le_mul_right (2^(k.toNat%64)) hx

theorem maskWord (x mask : UInt64) : ((.band : Bin).eval x mask).toNat ≤ mask.toNat := by
  simp only [IR.Bin.eval, UInt64.toNat_and]
  exact Nat.and_le_right

/-- Checking the number of whole rows suffices for any field contained
    inside one row. This uses division, so the guard never multiplies words. -/
theorem fieldFits (b : Bound) (idx row stop size width : Nat)
    (value : idx ≤ b.limit row) (active : row < stop) (lane : b.offset+width ≤ b.stride)
    (stride : 0 < b.stride) (whole : stop ≤ size/b.stride) : idx+width ≤ size := by
  have room := (Nat.le_div_iff_mul_le stride).mp whole
  have lap := Nat.mul_le_mul_right b.stride (Nat.succ_le_of_lt active)
  rw [Nat.succ_mul] at lap
  unfold Bound.limit at value
  omega

open Facts

def actual (slots : Nat → UInt64) : Arg → UInt64
  | .lit n => n
  | .reg i => slots i

def Valid (facts : Facts) (slots : Nat → UInt64) (row : Nat) :=
  ∀ x b, bound facts x = some b → (actual slots x).toNat ≤ b.limit row

private theorem Bound.kept {a b : Bound} (h : a.keep = some b) : b = a := by
  unfold Bound.keep at h
  split at h <;> simp_all

private theorem product_sound (valid : Valid facts slots row)
    (hit : product facts x k = some out) :
    (actual slots x * k).toNat ≤ out.limit row := by
  cases found : bound facts x with
  | none => simp [product,found] at hit
  | some a =>
    have kept : (a.scale k.toNat).keep = some out := by simpa [product,found] using hit
    rw [Bound.kept kept]
    exact scaleWord a _ _ (valid x a found)

/-- The transfer actually selected by the analyzer is an upper bound for
    the Core word operation, including arithmetic that wraps. -/
theorem arithmetic_sound (valid : Valid facts slots row)
    (hit : arithmetic facts op x y = some out) :
    (op.eval (actual slots x) (actual slots y)).toNat ≤ out.limit row := by
  cases op with
  | add =>
    cases a : bound facts x with
    | none => simp [arithmetic,a] at hit
    | some bx =>
      cases b : bound facts y with
      | none => simp [arithmetic,a,b] at hit
      | some by' =>
        have kept : (bx.add by').keep = some out := by simpa [arithmetic,a,b] using hit
        rw [Bound.kept kept]
        exact addWord bx by' _ _ (valid x bx a) (valid y by' b)
  | mul =>
    cases y with
    | lit k =>
      cases x <;> exact product_sound (k := k) valid (by simpa [arithmetic] using hit)
    | reg j =>
      cases x with
      | reg i => simp [arithmetic] at hit
      | lit k =>
        simpa [IR.Bin.eval,actual,UInt64.mul_comm] using
          (product_sound (x := .reg j) (k := k) valid (by simpa [arithmetic] using hit))
  | shl =>
    cases y with
    | reg _ => simp [arithmetic] at hit
    | lit k =>
      cases a : bound facts x with
      | none => simp [arithmetic,a] at hit
      | some bx =>
        have kept : (bx.scale (2^(k.toNat%64))).keep = some out := by
          simpa [arithmetic,a] using hit
        rw [Bound.kept kept]
        exact shiftWord bx _ k (valid x bx a)
  | band =>
    cases y with
    | lit mask =>
      cases x <;> simp [arithmetic] at hit <;> subst out <;>
        simpa [Bound.limit] using maskWord _ mask
    | reg j =>
      cases x with
      | reg _ => simp [arithmetic] at hit
      | lit mask =>
        simp [arithmetic] at hit
        subst out
        simpa [IR.Bin.eval,actual,Bound.limit,UInt64.and_comm] using maskWord (slots j) mask
  | sub | mulHi | xor | shr | bor | order | ashr _ | lanes _ _ =>
    cases x <;> cases y <;> simp [arithmetic] at hit

theorem coveredField (coverage : Bound.cover b width cap = some need)
    (value : idx ≤ b.limit row) (active : row < stop) (room : stop ≤ size/need.stride) :
    idx+width ≤ size := by
  unfold Bound.cover at coverage
  split at coverage
  · rename_i inside
    cases coverage
    exact fieldFits b idx row stop size width value active inside.2 inside.1 room
  · contradiction

end Vive.Core.IndexedRows
