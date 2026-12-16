-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Encoding
import Vive.IEEE.C

/-! IEEE literals, evaluation order and word operands shared by C workers. -/
namespace Vive.Core.Native

/-- A hexadecimal floating literal represents every finite IEEE value exactly,
    including subnormals and signed zero. Keep special payloads as raw bits. -/
def fpLiteral (p : IEEE.Precision) (bits : UInt64) : String :=
  match IEEE.decode p (BitVec.ofNat p.width bits.toNat) with
  | .finite negative sig scale =>
    let suffix := if p == .binary32 then "f" else ""
    let value := "0x" ++ String.mk (Nat.toDigits 16 sig) ++ s!"p{scale}{suffix}"
    if negative then "(-" ++ value ++ ")" else value
  | _ => p.cLoad s!"UINT{p.width}_C({bits})"

def squareRoot (p : IEEE.Precision) (raw : String) (inDomain := false) : String :=
  let root := if inDomain then "VV_IEEE_DOMAIN_SQRT" else "VV_IEEE_SQRT"
  p.cBits s!"{root}{p.width}({p.cLoad raw})"

def orderedInteger (x : String) := s!"VV_IEEE_INTEGER_OPERAND({x})"

def orderedValue (x : String) := s!"VV_IEEE_EVAL({x})"

def checkedResult (admitted : Bool) (x : String) (word := false) :=
  let order := if admitted then "VV_IEEE_EVAL" else "VV_IEEE_TRAPPING"
  let suffix := if word then "_WORD" else ""
  s!"{order}{suffix}({x})"

/-- A Core word carries unsigned integers directly and signed integers sign-extended to 64 bits. -/
def nativeWordOperand (kind : IEEE.InputKind) (v : String) : String :=
  match kind with
  | .u32 => s!"(uint32_t){v}"
  | .i32 => s!"(int32_t)(uint32_t){v}"
  | .i64 => s!"(int64_t){v}"
  | .u64 | .fp _ => v

/-- Shift the canonical i32 interval to [0, UINT32_MAX] in word arithmetic. -/
def signed32Offset (v : String) := "(" ++ v ++ " + UINT64_C(0x80000000))"

end Vive.Core.Native
