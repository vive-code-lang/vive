-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Views.Reader

/-! Read a conditional memcmp and its following scalar comparison.
    Both pointer offsets and the byte count use the same initial
    index. Keep all three destinations of the sign test. -/
namespace Vive.C.Views.Scan
open Scalar (Expr Place)
open Counted (operand constant bump)

open Read (skip arg target)

structure Region where
  index : Place
  left : Place
  right : Place
  deriving Repr, DecidableEq

structure Edges where
  less : String
  equal : String
  greater : String
  deriving Repr, DecidableEq

def Edges.choose (e : Edges) : Ordering → String
  | .lt => e.less
  | .eq => e.equal
  | .gt => e.greater

/-- The worker fills in these scalar labels after it reads the complete body. -/
structure Path where
  second : String
  check : String
  inc : String
  latch : String
  order : String
  left : Place
  right : Place
  firstNo : Option String
  secondNo : Option String
  loadAfter : Option String
  incAfter : Option String
  overflow : Option String
  deriving Repr, DecidableEq

structure Plan where
  region : Region
  limit : Expr
  edges : Edges
  body : String
  head : String := ""
  path? : Option Path := none
  deriving Repr, DecidableEq

def Plan.loadAfter (p : Plan) := p.path?.bind (·.loadAfter)
def Plan.incAfter (p : Plan) := p.path?.bind (·.incAfter)

def bound := operand (.name "end")
def active (idx : Place) (stop : Expr) := Expr.binary .lt (operand idx) stop
def span (v : Place) := Expr.binary .le bound (operand (.field v "len"))

def Region.test (r : Region) := Expr.andAlso (.andAlso (active r.index bound) (span r.left)) (span r.right)
def Region.extent (r : Region) := Expr.binary .sub bound (operand r.index)
def Plan.condition (p : Plan) := active p.region.index p.limit

private def address : Read (Place × Place) := do
  let .binary .add (.load (.outer (.field view "data"))) (.load (.outer index)) ←
    Scalar.Parser.expression {} | failure
  skip ","
  return (view,index)

private def call : Read Region := do
  let guard_ ← arg "; if ("
  skip ") { const int cmp = (memcmp)("
  let (l,x) ← address
  let (r,y) ← address
  guard (x == y)
  let area : Region := ⟨x,l,r⟩
  guard (guard_ == area.test && (← Scalar.Parser.expression {}) == area.extent)
  skip ");"
  return area

private def targets : Read Edges := do
  let less ← target "if (cmp < 0)"
  let more ← target "if (cmp > 0)"
  let eq ← Scalar.Parser.jump
  skip "} }"
  return ⟨less,eq,more⟩

def parse : Read Plan := do
  let limit ← arg "{ const uint64_t end ="
  let r ← call
  let edges ← targets
  let .branch c body done_ ← Counted.Statement.parse | failure
  guard (c == active r.index limit && done_ == edges.equal)
  return ⟨r,limit,edges,body,"",none⟩

end Vive.C.Views.Scan
