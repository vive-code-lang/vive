-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitCount
import Vive.Core.IR.Word

namespace Vive.C

def word (slot : Nat → String) : Vive.Core.IR.Arg → String
  | .lit value => s!"UINT64_C({value})"
  | .reg index => slot index

def countZeros (side : BitEnd) (narrow : Bool) (x : String) : String :=
  let name := if side == .low then "vv_ctz64" else "vv_clz64"
  let name := if narrow then name ++ "_from32" else name
  s!"{name}({x})"

def compare (op : Vive.Core.IR.Cmp) (x y : String) : String :=
  x ++ (match op with | .eq => " == " | .lt => " < " | .le => " <= ") ++ y

def signedShiftName (prefixName : String) (width : Vive.Core.IR.WordWidth) :=
  prefixName ++ "ashr" ++ toString width.bits

def laneName (namePrefix : String) (op : Vive.Core.IR.LaneOp) (width : Vive.Core.IR.LaneWidth) :=
  s!"{namePrefix}lane_{op.name}_{width.bits}"

def binary (op : Vive.Core.IR.Bin) (x y : String) (prefixName := "") : String := match op with
  | .add => s!"{x} + {y}" | .sub => s!"{x} - {y}" | .mul => s!"{x} * {y}"
  | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}" | .xor => s!"{x} ^ {y}"
  | .shl => s!"{x} << ({y} & 63)" | .shr => s!"{x} >> ({y} & 63)"
  | .mulHi => s!"vv_word_product({x}, {y}).hi"
  | .order => s!"({x} < {y} ? UINT64_C(0) : UINT64_C(1)) + ({x} > {y} ? UINT64_C(1) : UINT64_C(0))"
  | .lanes fn width => s!"{laneName prefixName fn width}({x}, {y})"
  | .ashr width => s!"(uint64_t){signedShiftName prefixName width}((uint{width.bits}_t)({x}), {y})"

/-- Expose the signed operation at its declared width and extend its result
    at the use site. This keeps chains of narrow shifts and products narrow
    through C inlining. The portable path shifts a nonnegative magnitude. -/
def signedHelper (namePrefix : String) (width : Vive.Core.IR.WordWidth) : String :=
  let bits := width.bits
  String.intercalate "\n" [
    s!"static inline int{bits}_t {signedShiftName namePrefix width}(uint{bits}_t bits, uint64_t amount) " ++ "{",
    s!"  const unsigned k = (unsigned)(amount & {bits - 1});",
    "#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)",
    s!"  int{bits}_t value;",
    "  (memcpy)(&value, &bits, sizeof value);",
    "  return value >> k;",
    "#else",
    s!"  if (bits <= INT{bits}_MAX) return (int{bits}_t)(bits >> k);",
    s!"  return -1 - (int{bits}_t)((uint{bits}_t)~bits >> k);",
    "#endif",
    "}"]

end Vive.C
