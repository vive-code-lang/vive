-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.Portable

/-! Expected parsed expressions at the boundary between C and the
    packed field specification. Separate field extraction, arithmetic
    and placement to retain each implicit conversion in the C model. -/
namespace Vive.C.Scalar.Packed
open Core.IR (LaneWidth LaneOp)

def ty : LaneWidth → CType
  | .b8 => .fixed ⟨false,.u8⟩ | .b16 => .fixed ⟨false,.u16⟩ | .b32 => .u32

def load (id : String) := Expr.load (.outer (.name id))
def int (n : Nat) := Expr.literal .int n
def limit : LaneWidth → Expr
  | .b8 => int 255 | .b16 => int 65535 | .b32 => .cast .u32 (.literal .i64 4294967295)

def position (w : LaneWidth) := Expr.binary .mul (load "i") (int w.bits)

def extract (w : LaneWidth) (id : String) :=
  Expr.cast (ty w) (.binary .shr (load id) (position w))

def distance (w : LaneWidth) := Expr.cast (ty w) (.binary .band (load "b") (int (w.bits-1)))

def odd := Expr.binary .band (load "i") (int 1)

def spread (w : LaneWidth) (start : Nat) := Expr.binary .mul
  (.binary .add (.binary .div (load "i") (int 2)) (int start)) (int w.bits)

def widen (w : LaneWidth) (start : Nat) : Expr := .cond odd (int 0) (.binary .shr (load "a") (spread w start))

def first (w : LaneWidth) := Expr.binary .lt (load "i") (int (64/w.bits/2))

def offset (w : LaneWidth) := Expr.binary .mul (.binary .rem (load "i") (int (64/w.bits/2))) (int (w.bits*2))

def pack (w : LaneWidth) : Expr := .binary .shr (.cond (first w) (load "a") (load "b")) (offset w)

def expr (op : LaneOp) (w : LaneWidth) : Expr :=
  let x := load "x"
  let y := load "y"
  let test := Expr.binary .lt x y
  let smaller := Expr.cond test x y
  let larger := Expr.cond test y x
  let half := Expr.binary .shr (.binary .xor x y) (int 1)
  match op with
  | .add => .binary .add x y
  | .sub => .binary .sub x y
  | .mul | .dot => .binary .mul x y
  | .addSat => .cond (.binary .lt (.binary .sub (limit w) x) y) (limit w) (.binary .add x y)
  | .subSat => .cond test (int 0) (.binary .sub x y)
  | .min => smaller
  | .max => larger
  | .absdiff => .binary .sub larger smaller
  | .avg => .binary .add (.binary .band x y) half
  | .avgUp => .binary .sub (.binary .bor x y) half
  | .shl => .binary .shl x (distance w)
  | .shr => .binary .shr x (distance w)
  | .splat => .cast (ty w) (load "a")
  | .widenLo => widen w 0
  | .widenHi => widen w (64/w.bits/2)
  | .pack => pack w
  | .sum => x

inductive Sources where
  | raw | left | both
  deriving DecidableEq, Repr

def sources : LaneOp → Sources
  | .widenLo | .widenHi | .pack | .splat => .raw
  | .sum | .shl | .shr => .left
  | _ => .both

def fields (w : LaneWidth) : Sources → List Bind
  | .raw => []
  | .left => [("x",extract w "a")]
  | .both => [("x",extract w "a"),("y",extract w "b")]

def place (w : LaneWidth) (v : Expr) := Expr.binary .shl (.cast .u64 (.cast (ty w) v)) (position w)

def reduces : LaneOp → Bool
  | .sum | .dot => true
  | _ => false

def loop (op : LaneOp) (w : LaneWidth) : Loop :=
  ⟨64/w.bits,fields w (sources op),if reduces op then .add else .bor,
    if reduces op then expr op w else place w (expr op w)⟩

end Vive.C.Scalar.Packed
