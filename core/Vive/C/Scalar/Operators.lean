-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitCount
import Vive.C.Scalar.Types

/-! Scalar operation tags and the names and widths of word counters.
    The integer and storage grammars use these without evaluating them. -/
namespace Vive.C.Scalar

inductive Unary where
  | negate | invert | logicalNot
  deriving DecidableEq, Repr

inductive Binary where
  | mul | div | rem | add | sub | shl | shr
  | lt | le | gt | ge | eq | ne
  | band | bor | xor
  deriving DecidableEq, Repr

/-- GCC/Clang generic arithmetic builtins take mathematical operands. The
    assignment to the object and the overflow indication are separate. -/
inductive Builtin where
  | add | sub | mul
  deriving DecidableEq, Repr

inductive Counter where
  | full (side : BitEnd)
  | from32 (side : BitEnd)
  deriving Repr, DecidableEq

def Counter.side : Counter → BitEnd
  | .full s | .from32 s => s

def Counter.parameter : Counter → CType
  | .full _ => .u64
  | .from32 _ => .u32

def Counter.parse? : String → Option Counter
  | "vv_clz64" => some (.full .high)
  | "vv_ctz64" => some (.full .low)
  | "vv_clz64_from32" => some (.from32 .high)
  | "vv_ctz64_from32" => some (.from32 .low)
  | _ => none

def Counter.builtin? : String → Option Counter
  | "__builtin_clzll" => some (.full .high)
  | "__builtin_ctzll" => some (.full .low)
  | "__builtin_clz" => some (.from32 .high)
  | _ => none

end Vive.C.Scalar
