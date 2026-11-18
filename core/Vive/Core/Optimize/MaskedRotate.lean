-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.MaskedRotate

/-- An unsigned right shift and the complementary left shift are joined
    and then truncated to a byte, halfword or word. -/
structure Run where
  width : WordWidth
  leftFirst : Bool
  complement : Nat
  second : Nat
  merged : Nat
  result : Nat
  finish : Nat

private def pair (a b x y : Arg) : Bool :=
  (a == x && b == y) || (a == y && b == x)

/-- The source and count still denote their incoming values at each read.
    Every original interior instruction remains available as a branch target. -/
def afterShift? (p : CheckedProc) (op : Bin) (first : Nat) (source count : Arg) (next : Nat) : Option Run := do
  let leftFirst ← match op with | .shl => some true | .shr => some false | _ => none
  let .step (.bin .sub complement (.lit size) n) atSecond _ ← p.code[next]? | none
  let width ← match size.toNat with
    | 8 => some IR.WordWidth.u8 | 16 => some IR.WordWidth.u16 | 32 => some IR.WordWidth.u32 | _ => none
  guard (n == count && n != .reg first && source != .reg first && source != .reg complement &&
    first != complement)
  let .step (.bin nextOp second input shift) atMerge _ ← p.code[atSecond]? | none
  let opposite : Bool := match nextOp with | .shl => !leftFirst | .shr => leftFirst | _ => false
  guard opposite
  guard (input == source && shift == .reg complement && second != first)
  let .step (.bin .bor merged a b) atMask _ ← p.code[atMerge]? | none
  guard (pair a b (.reg first) (.reg second))
  let .step (.bin .band result x y) finish _ ← p.code[atMask]? | none
  guard (pair x y (.reg merged) (.lit (UInt64.ofNat (2^width.bits-1))))
  return { width, leftFirst, complement, second, merged, result, finish }

end Vive.Core.MaskedRotate
