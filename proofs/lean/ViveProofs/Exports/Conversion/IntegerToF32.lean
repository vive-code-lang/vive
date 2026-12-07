-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.IntegerToF32
import ViveProofs.Exports.Conversion

namespace ViveProofs.Exports.Conversion

open Arithmetic.IntegerToF32 (schema Input law)
open Arithmetic.Ambient (Rounds modeDirection round_spec round_iff)

/-- The parsed scalar export succeeds and stores the uniquely rounded
    binary32 bits. The mode is an explicit word. Host rounding controls,
    flags, traps and native row providers are outside this result. -/
theorem integer_to_f32 (c : CertifiedFile files name req schema) (x : Input)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incomingWords x.args) dst caller fuel = .returned ok out) ↔
      ok = true ∧ ∃ bits, Rounds .binary32 (modeDirection x.mode x.negative) x.negative
        x.number.natAbs 1 0 bits ∧ out = publication caller dst bits.toNat := by
  rw [delivered_iff c law x ready]
  constructor
  · rintro ⟨yes,stored⟩
    exact ⟨yes,x.bits,round_spec Nat.zero_lt_one,stored⟩
  · rintro ⟨yes,bits,rounded,stored⟩
    rw [← (round_iff Nat.zero_lt_one).mpr rounded] at stored
    exact ⟨yes,stored⟩

end ViveProofs.Exports.Conversion
