-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Surface

/-- Scalar integer operators, before selecting a carrier or planning overflow checks. -/
inductive IntegerOp where
  | add | sub | mul | div | rem | wrapAdd | wrapSub | wrapMul
  | band | bor | xor | shiftL | shiftR | wrapShiftL | wrapShiftR
  deriving BEq

namespace IntegerOp

/-- A shift takes its result type from the data, independently of the count. -/
def shift? : String → Option IntegerOp
  | "<<" => some .shiftL | ">>" => some .shiftR
  | "<<%" => some .wrapShiftL | ">>%" => some .wrapShiftR
  | _ => none

def parse? : String → Option IntegerOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "+%" => some .wrapAdd | "-%" => some .wrapSub | "*%" => some .wrapMul
  | "/" => some .div | "%" => some .rem
  | "&" => some .band | "|" => some .bor | "^" => some .xor
  | op => shift? op

def shifts (op : IntegerOp) := op matches .shiftL | .shiftR | .wrapShiftL | .wrapShiftR

def wraps (op : IntegerOp) := op matches .wrapAdd | .wrapSub | .wrapMul | .wrapShiftL | .wrapShiftR

/-- A wrapping scope leaves division, remainder and bitwise operations unchanged. -/
def wrapping : IntegerOp → IntegerOp
  | .add => .wrapAdd | .sub => .wrapSub | .mul => .wrapMul
  | .shiftL => .wrapShiftL | .shiftR => .wrapShiftR
  | op => op

/-- Checked and wrapping forms use the same unsigned Core operation.
    The checked form also needs guards for its count and result. -/
def wordOpcode : IntegerOp → String
  | .add | .wrapAdd => "add" | .sub | .wrapSub => "sub" | .mul | .wrapMul => "mul"
  | .div | .rem => "divmod"
  | .band => "and" | .bor => "or" | .xor => "xor"
  | .shiftL | .wrapShiftL => "shl" | .shiftR | .wrapShiftR => "shr"

def fixedOpcode (op : IntegerOp) : String :=
  "int." ++ match op with
    | .div => "div" | .rem => "rem"
    | .wrapAdd => "wrap_add" | .wrapSub => "wrap_sub" | .wrapMul => "wrap_mul"
    | .shiftL => "shift_left" | .shiftR => "shift_right"
    | _ => op.wordOpcode

end IntegerOp
end Vive.Surface
