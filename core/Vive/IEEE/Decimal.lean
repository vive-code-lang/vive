-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Encoding

/-! Decimal literals at their destination precision. -/
namespace Vive.IEEE

/-- Round a lexed positive decimal directly at the requested precision.
    Outside these decimal orders even the half-subnormal and overflow
    rounding boundaries have already been crossed. -/
def ofDecimal (p : Precision) (spelling : String) : Raw p := Id.run do
  let parts := ((spelling.replace "_" "").toLower).splitOn "e"
  let exponent := (parts[1]?.getD "0").replace "+" ""
  let digits := parts.head!.splitOn "."
  let fraction := digits[1]?.getD ""
  let significant := (digits.head! ++ fraction).dropWhile (· == '0')
  if significant.isEmpty then return zero p false
  let shift := exponent.toInt! - Int.ofNat fraction.length
  let order := shift + Int.ofNat significant.length - 1
  if order < (if p == .binary32 then -46 else -324) then return zero p false
  if order > (if p == .binary32 then 38 else 308) then return infinity p false
  return pack p false (significant.toNat! * 10^shift.toNat) (10^(-shift).toNat) 0

end Vive.IEEE
