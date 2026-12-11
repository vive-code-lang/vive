-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Model
import Vive.Core.ByteRanges.Overlap
import Vive.C.Scalar.Header.Tokens

/-! These routines share the unsigned 64-bit address model.
    The host supplies the positive size and alignment of a C object. -/
namespace Vive.C.Views.Runtime.Elements
open Core.ByteRanges
open Scalar.Header (functionTokens complete)

/-- Require each complete definition before interpreting the typed guard,
    its optional publication and the helper for a nonempty interval. -/
def read (header : String) : Option Unit := do
  let capacity ← functionTokens header "vv_byte_capacity" "const void *data" "size_t"
  complete "uintptr_t base = (uintptr_t)data;
    if (SIZE_MAX == UINTPTR_MAX && (uintptr_t)(void *)0 == 0)
      return (size_t)(0 - base);
    uintmax_t tail = UINTPTR_MAX - base;
    size_t room = tail >= SIZE_MAX ? SIZE_MAX : (size_t)tail + 1;
    return data ? room : 0;
    }" capacity
  let params := "const void *data, size_t count, size_t size, size_t alignment"
  let valid ← functionTokens header "vv_element_range_valid" params
  complete "return count <= ((uintptr_t)data % alignment ? 0 : vv_byte_capacity(data) / size);
    }" valid
  let object ← functionTokens header "vv_object_range" "const void *p, size_t width" "vv_addr_range"
  complete "uintptr_t first = (uintptr_t)p;
    vv_addr_range range = {first, first + (width - 1)};
    return range;
    }" object
  let opened ← functionTokens header "vv_element_range_open" ("vv_addr_range *range," ++ params)
  complete "if (!vv_element_range_valid(data, count, size, alignment)) return false;
    vv_addr_range empty = {UINTPTR_MAX, 0};
    *range = count ? vv_object_range(data, count * size) : empty;
    return true;
    }" opened

private def limit : UInt64 := 0xffffffffffffffff

/-- On the flat target size_t and uintptr_t are unsigned 64-bit words,
    and null has address zero. The first capacity branch always returns. -/
def capacity (base : UInt64) := 0 - base

def valid (base count size alignment : UInt64) : Bool :=
  decide (count ≤ if base % alignment = 0 then capacity base / size else 0)

/-- Refusal leaves the destination untouched. -/
def open_ (base count size alignment : UInt64) : Option Bounds :=
  if valid base count size alignment then
    some (if count = 0 then (limit,0) else (base,base + (count * size - 1)))
  else none

theorem bytes (v : View) : decide (v.size ≤ capacity v.base) = Core.ByteRanges.valid v := by
  apply Bool.eq_iff_iff.mpr
  rw [← opens_eq_valid, ← AddressWord.opens64, AddressWord.opens_negated_extent (by decide)]
  simp [AddressWord.ofView, UInt64.le_iff_toBitVec_le, capacity]

theorem valid_iff (base count size alignment : UInt64) (_hs : 0 < size.toNat) (_ha : 0 < alignment.toNat) :
    valid base count size alignment = true ↔
      count.toNat ≤ AddressWord.elementLimit base.toBitVec (2^64-1) size.toNat alignment.toNat := by
  have aligned : (base.toBitVec.toNat % alignment.toNat = 0) ↔ base % alignment = 0 := by
    simp [←UInt64.toNat_inj, UInt64.toNat_mod]
  have extent : (capacity base).toBitVec = -base.toBitVec := by simp [capacity]
  rw [AddressWord.elementLimit_negated_extent, ←extent]
  simp only [valid, decide_eq_true_eq, aligned]
  split <;> simp [UInt64.le_iff_toNat_le, UInt64.toNat_div]

theorem opened (base count size alignment : UInt64) (mode : Memory.Mode) (hs : 0 < size.toNat) (ha : 0 < alignment.toNat) :
    open_ base count size alignment = if valid base count size alignment then
      some (bounds ⟨base, count * size, mode⟩) else none := by
  unfold open_
  split <;> try rfl
  rename_i h
  have limit_ := (valid_iff _ _ _ _ hs ha).mp h
  have extent := ((AddressWord.elements_open_iff (by decide) _ _ _ _ _ hs).mp limit_).2.1
  have full : (count * size).toNat = count.toNat * size.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have empty : count * size = 0 ↔ count = 0 := by
    simp [←UInt64.toNat_inj, full, Nat.mul_eq_zero, Nat.ne_of_gt hs]
  simp [bounds, empty, limit]

end Vive.C.Views.Runtime.Elements
