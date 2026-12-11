-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Signature

/-! Read the source of a supplied synchronous C provider. The supported integer literal forms have defined values at the target’s 64-bit word width. -/
namespace Vive.C.Callback

/-- The supplied text is the active definition, or a C file with a
    top-level non-static definition beginning and ending on its own
    lines. Active preprocessing and linkage are assumptions. -/
def hostDefinition (text symbol : String) : Option String :=
  Scalar.Header.functionText text ("bool " ++ symbol ++ "(")

def Parser.number : Parser.Read UInt64
  | .name "UINT64_MAX" :: ts => some (UInt64.ofNat (2^64-1),ts)
  | .number n :: ts => if n < 2^63 then some (UInt64.ofNat n,ts) else none
  | .unsigned n :: ts | .unsignedInt n :: ts
  | .name "UINT64_C" :: .symbol "(" :: .number n :: .symbol ")" :: ts =>
    if n < 2^64 then some (UInt64.ofNat n,ts) else none
  | _ => none

end Vive.C.Callback
