-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Scalar.Header.Tokens

/-! Read a conditional memcmp and its following scalar comparison.
    Both pointer offsets and the byte count use the same initial
    index. Keep all three destinations of the sign test. -/
namespace Vive.C.Views.Scan
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

open Scalar.Parser (expression jump)
open Scalar.Header (consume)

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

private def address (ts : Tokens) : Option (Place × Place × Tokens) := do
  let (.binary .add (.load (.outer (.field view "data"))) (.load (.outer index)),.symbol "," :: tail) ← expression {} ts | none
  return (view,index,tail)

private def pair (ts : Tokens) : Option (Region × Tokens) := do
  let (l,x,rest) ← address ts
  let (r,y,rest) ← address rest
  guard (x = y)
  return (⟨x,l,r⟩,rest)

private def call (ts : Tokens) : Option (Region × Tokens) := do
  let (guard_,rest) ← expression {} ts
  let ts ← consume ") { const int cmp = (memcmp)(" rest
  let (r,rest) ← pair ts
  let (n,tail) ← expression {} rest
  guard (guard_ = r.test ∧ n = r.extent)
  return (r,← consume ");" tail)

private def targets (ts : Tokens) : Option (Edges × Tokens) := do
  let (less,rest) ← jump (← consume "if (cmp < 0)" ts)
  let (more,rest) ← jump (← consume "if (cmp > 0)" rest)
  let (eq,rest) ← jump rest
  return (⟨less,eq,more⟩,← consume "} }" rest)

def parse (tokens : Tokens) : Option (Plan × Tokens) := do
  let ts ← consume "{ const uint64_t end =" tokens
  let (limit,rest) ← expression {} ts
  let (r,rest) ← call (← consume "; if (" rest)
  let (edges,rest) ← targets rest
  let (.branch c body eq,tail) ← Counted.Statement.parse rest | none
  guard (c = active r.index limit ∧ eq = edges.equal)
  return (⟨r,limit,edges,body,"",none⟩,tail)

end Vive.C.Views.Scan
