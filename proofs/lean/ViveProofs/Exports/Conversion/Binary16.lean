-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Conversion
import ViveProofs.Arithmetic.Binary16.WidenResult
import ViveProofs.Arithmetic.Binary16.NarrowResult

/-!
# VC-001 · Exact numerical postconditions on public binary16 exports

A certificate is indexed by the captured source files, requested
entry and exported C symbol. It covers each ordinary worker call
up to the public result store. On any word input and writable
destination, the returned status is true and the result is uniquely
determined by the specified numerical value and NaN policy.
-/

namespace ViveProofs.Exports.Conversion

open Arithmetic.Binary16 (widening wide wideWord widen_law wide_exact expanded low16 decoded)

/-- The complete emitted C call succeeds, and its destination holds
    the unique binary32 encoding of the exact expansion and policy. -/
theorem half_widen (c : CertifiedFile files name req (widening mode)) (w : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming w) dst caller fuel = .returned ok out) ↔
      ok = true ∧ ∃ bits, Vive.IEEE.decode .binary32 bits = expanded mode (decoded (low16 w)) ∧
        out = publication caller dst bits.toNat := by
  rw [returned_iff c (widen_law mode) w ready]
  constructor
  · rintro ⟨yes, stored⟩
    exact ⟨yes, wide mode (low16 w), wide_exact .., stored⟩
  · rintro ⟨yes, bits, eq, stored⟩
    have unique := Arithmetic.Floating.decode_inj (eq.trans (wide_exact mode (low16 w)).symm)
    rw [unique] at stored
    exact ⟨yes, stored⟩

open Arithmetic.Binary16 (narrowing narrow_law Narrows fields narrow_spec)

/-- All four narrowing functions return exactly the half-precision
    encoding selected by a single rounding from the source precision.
    The whole caller store is specified, including the result slot. -/
theorem half_narrow (c : CertifiedFile files name req (narrowing p raw)) (w : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming w) dst caller fuel = .returned ok out) ↔
      ok = true ∧ ∃ bits, Narrows p raw (Arithmetic.Binary16.incoming p w) (fields bits) ∧
        out = publication caller dst bits.toNat := by
  rw [returned_iff c (narrow_law p raw) w ready]
  constructor
  · rintro ⟨yes, stored⟩
    exact ⟨yes, _, narrow_spec raw _, stored⟩
  · rintro ⟨yes, bits, rounding, stored⟩
    rw [← (Arithmetic.Binary16.narrow_iff ..).mpr rounding] at stored
    exact ⟨yes, stored⟩

end ViveProofs.Exports.Conversion
