-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.Vector

namespace Vive.C.Scalar.Packed.Vector
open Core.IR (LaneWidth LaneOp)

def reads : LaneOp → Sources
  | .widenLo | .widenHi => .left
  | .pack => .both
  | op => sources op

def maximum (w : LaneWidth) := Expr.cast (ty w) (limit w)

def saturate (w : LaneWidth) := Expr.cond (.binary .lt (.binary .sub (maximum w) (load "x")) (load "y"))
  (maximum w) (.binary .add (load "x") (load "y"))

def order (w : LaneWidth) (start i : Nat) := start + i/2 + (if i % 2 = 0 then 0 else size w)

def operation (op : LaneOp) (w : LaneWidth) : Operation :=
  let indices := List.range (size w)
  match op with
  | .addSat => .element (saturate w)
  | .widenLo => .shuffle false (indices.map (order w 0))
  | .widenHi => .shuffle false (indices.map (order w (size w/2)))
  | .pack => .shuffle true (indices.map (2*·))
  | .sum => .sum (2*w.bits)
  | .dot => .dot (2*w.bits) (min 64 (4*w.bits))
  | _ => .element (expr op w)

def code (op : LaneOp) (w : LaneWidth) : Code := ⟨reads op, operation op w⟩

end Vive.C.Scalar.Packed.Vector
