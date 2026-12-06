-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Model
import Vive.C.Scalar.Header.Tokens

/-! These three fixed routines share the unsigned 64-bit address model.
    The host supplies the positive size and alignment of a C object. -/
namespace Vive.C.Views.Runtime.Elements
open Core.ByteRanges
open Scalar.Header (functionTokens complete)

/-- Require each complete definition before interpreting the typed guard,
    its optional publication and the helper for a nonempty interval. -/
def read (header : String) : Option Unit := do
  let params := "const void *data, size_t count, size_t size, size_t alignment"
  let valid ← functionTokens header "vv_element_range_valid" params
  complete "uintptr_t base = (uintptr_t)data;
    uintmax_t tail = UINTPTR_MAX - base;
    size_t room = tail >= SIZE_MAX ? SIZE_MAX : (size_t)tail + 1;
    return count <= (data && !(base % alignment) ? room / size : 0);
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

def room (base : UInt64) : UInt64 :=
  let tail := limit - base
  if tail ≥ limit then limit else tail + 1

def valid (base count size alignment : UInt64) : Bool :=
  decide (count ≤ if base ≠ 0 ∧ base % alignment = 0 then room base / size else 0)

/-- Refusal leaves the destination untouched. -/
def open_ (base count size alignment : UInt64) : Option Bounds :=
  if valid base count size alignment then
    some (if count = 0 then (limit,0) else (base,base + (count * size - 1)))
  else none

theorem room_eq (base : UInt64) : (room base).toNat = min (2^64-1) (2^64-base.toNat) := by
  have max_ : limit.toNat = 2^64-1 := rfl
  have range := base.toNat_lt
  have le : base ≤ limit := UInt64.le_iff_toNat_le.mpr (by omega)
  have tail := UInt64.toNat_sub_of_le limit base le
  simp only [room]
  split <;> rename_i h
  · have := UInt64.le_iff_toNat_le.mp h
    omega
  · change ¬ limit ≤ limit - base at h
    rw [UInt64.le_iff_toNat_le] at h
    rw [UInt64.toNat_add]
    change ((limit - base).toNat + 1) % 2^64 = _
    omega

theorem valid_iff (base count size alignment : UInt64) (_hs : 0 < size.toNat) (_ha : 0 < alignment.toNat) :
    valid base count size alignment = true ↔
      count.toNat ≤ AddressWord.elementLimit base.toBitVec (2^64-1) size.toNat alignment.toNat := by
  have aligned : (base.toBitVec ≠ 0 ∧ base.toBitVec.toNat % alignment.toNat = 0) ↔
      base ≠ 0 ∧ base % alignment = 0 := by
    simp [AddressWord.toBitVec64_eq_zero, ←UInt64.toNat_inj, UInt64.toNat_mod]
  simp only [valid, decide_eq_true_eq, AddressWord.elementLimit, aligned]
  split <;> simp [UInt64.le_iff_toNat_le, UInt64.toNat_div, room_eq]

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
