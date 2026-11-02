-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.C

def word (slot : Nat → String) : Vive.Core.IR.Arg → String
  | .lit value => s!"UINT64_C({value})"
  | .reg index => slot index

def compare (op : Vive.Core.IR.Cmp) (x y : String) : String :=
  x ++ (match op with | .eq => " == " | .lt => " < " | .le => " <= ") ++ y

def signedShiftName (prefixName : String) (width : Vive.Core.IR.WordWidth) :=
  prefixName ++ "ashr" ++ toString width.bits

def binary (op : Vive.Core.IR.Bin) (x y : String) (prefixName := "") : String := match op with
  | .add => s!"{x} + {y}" | .sub => s!"{x} - {y}" | .mul => s!"{x} * {y}"
  | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}" | .xor => s!"{x} ^ {y}"
  | .shl => s!"{x} << ({y} & 63)" | .shr => s!"{x} >> ({y} & 63)"
  | .mulHi => s!"vv_word_product({x}, {y}).hi"
  | .order => s!"({x} >= {y}) + ({x} > {y})"
  | .ashr width => s!"{signedShiftName prefixName width}({x}, {y})"

/-- GCC and Clang implement arithmetic right shift for negative signed integers.
    Other targets use the unsigned identity (bits xor sign) / 2^k - sign / 2^k. -/
def signedHelper (namePrefix : String) (width : Vive.Core.IR.WordWidth) : String :=
  let bits := width.bits
  String.intercalate "\n" [
    "static inline uint64_t " ++ signedShiftName namePrefix width ++ "(uint64_t raw, uint64_t amount) {",
    s!"  const unsigned k = (unsigned)(amount & {bits - 1});",
    s!"  const uint{bits}_t bits = (uint{bits}_t)raw;",
    "#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)",
    s!"  int{bits}_t value;",
    "  (memcpy)(&value, &bits, sizeof value);",
    "  return (uint64_t)(int64_t)(value >> k);",
    "#else",
    s!"  const uint64_t sign = UINT64_C({(2 ^ (bits - 1) : Nat)});",
    "  return (((uint64_t)bits ^ sign) >> k) - (sign >> k);",
    "#endif",
    "}"]

end Vive.C
