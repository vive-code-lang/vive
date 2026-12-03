-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.VectorParser

/-! Both implementations of one named packed-word C helper. -/
namespace Vive.C.Scalar.Packed
open Core.IR (LaneOp LaneWidth)

abbrev Matches (name : String) (op : LaneOp) (w : LaneWidth) (text : String) :=
  readLoop name text = some (loop op w) ∧ Vector.read name w text = some (Vector.code op w)

def execute (vector : Bool) (name : String) (w : LaneWidth) (text : String) (a b : UInt64) : Option Number :=
  if vector then (Vector.read name w text).bind (·.apply w a b)
  else (readLoop name text).bind (·.apply a b)

end Vive.C.Scalar.Packed
