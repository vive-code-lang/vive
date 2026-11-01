-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IR.Word

namespace Vive.C

def word (slot : Nat → String) : IR.Arg → String
  | .lit value => s!"UINT64_C({value})"
  | .reg index => slot index

def compare (op : IR.Cmp) (x y : String) : String :=
  x ++ (match op with | .eq => " == " | .lt => " < " | .le => " <= ") ++ y

def signedShiftName (prefixName : String) (width : IR.WordWidth) :=
  prefixName ++ "ashr" ++ toString width.bits

def binary (op : IR.Bin frame) (x y : String) (prefixName := "") : String := match op with
  | .add => s!"{x} + {y}" | .sub => s!"{x} - {y}" | .mul => s!"{x} * {y}"
  | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}" | .xor => s!"{x} ^ {y}"
  | .shl => s!"{x} << ({y} & 63)" | .shr => s!"{x} >> ({y} & 63)"
  | .mulHi => s!"vv_word_product({x}, {y}).hi"
  | .order => s!"({x} >= {y}) + ({x} > {y})"
  | .ashr width => s!"{signedShiftName prefixName width}({x}, {y})"

end Vive.C
