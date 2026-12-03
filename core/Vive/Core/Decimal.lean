-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core

/-- A decimal integer has a nonempty magnitude, including after a minus
    sign. Substring.toNat? on its own treats an empty substring as zero. -/
def decimalInt? (text : String) : Option Int :=
  if text.get 0 == '-' then
    let digits := text.toSubstring.drop 1
    if digits.isEmpty then none else digits.toNat?.map fun n => -Int.ofNat n
  else text.toNat?.map Int.ofNat

end Vive.Core
