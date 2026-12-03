-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Conversion
import ViveProofs.Arithmetic.BFloat16.Result

/-!
# VC-001 · Public C exports for each scalar bfloat16 conversion

The source worker's decision tree includes any transitive ordinary
calls in the public module. The existing export certificate checks
its complete generated wrapper and worker group. The numerical law
therefore specifies the actual result written through the C
destination pointer, for every 64-bit input and valid destination.
-/

namespace ViveProofs.Exports.Conversion

open Vive.C.Scalar (Store)
open Arithmetic.BFloat16 (widening narrowing wideWord widen_law narrow_law low32 Narrows source fields narrow_spec)

/-- Raw or canonical bfloat16 widening has one possible public
    return, storing exactly the specified binary32 encoding. -/
theorem bfloat_widen (c : CertifiedFile files name req (widening mode)) (w : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming w) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (wideWord mode w) :=
  returned_iff c (widen_law mode) w ready

/-- Every public return of the narrowing operation stores the
    uniquely rounded bfloat16. This covers subnormal and overflow
    midpoints, signs of zero and canonicalization of any NaN. -/
theorem bfloat_narrow (c : CertifiedFile files name req narrowing) (w : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming w) dst caller fuel = .returned ok out) ↔
      ok = true ∧ ∃ bits, Narrows (source (low32 w)) (fields bits) ∧ out = publication caller dst bits.toNat := by
  rw [returned_iff c narrow_law w ready]
  constructor
  · rintro ⟨yes, stored⟩
    exact ⟨yes, _, narrow_spec _, stored⟩
  · rintro ⟨yes, bits, rounding, store⟩
    rw [← (Arithmetic.BFloat16.narrow_iff ..).mpr rounding] at store
    exact ⟨yes, store⟩

end ViveProofs.Exports.Conversion
