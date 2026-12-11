-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Core.IR.WordEquality
import Vive.C.Scalar.Values

/-! A packed helper identifier ends in lane_<operator>_<bits>. The
    identifier prefix belongs to the enclosing translation unit. -/
namespace Vive.C.Scalar.Packed
open Core.IR (LaneOp LaneWidth)

private def width? : List Char → Option (LaneWidth × List Char)
  | '8' :: '_' :: rest => some (.b8,rest)
  | '6' :: '1' :: '_' :: rest => some (.b16,rest)
  | '2' :: '3' :: '_' :: rest => some (.b32,rest)
  | _ => none

private def operator? : List Char → List Char → Option LaneOp
  | '_' :: 'e' :: 'n' :: 'a' :: 'l' :: _, name => LaneOp.parse? ("lane." ++ String.mk name)
  | c :: rest, name => operator? rest (c :: name)
  | [], _ => none

def parse? (name : String) : Option (LaneOp × LaneWidth) := do
  let (w,rest) ← width? name.toList.reverse
  return (← operator? rest [],w)

def invoke (op : LaneOp) (w : LaneWidth) (x y : Number) : Number :=
  ⟨.u64,(op.eval w (Core.intWord x.val) (Core.intWord y.val)).toNat⟩

end Vive.C.Scalar.Packed
