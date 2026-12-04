-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Scan.Cursor

/-! Describe the ordinary control positions used to compare a pair.
    Private labels identify proof projections into the scalar
    control graph. The parsed call keeps its actual destinations. -/
namespace Vive.C.Views.Scan
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

open Counted (Statement)

def copy (name : String) := name ++ "_@compare"
def Plan.direct (p : Plan) := p.head ++ "_@fallback"
def Plan.testLabel (p : Plan) := copy p.head
def Plan.choices (p : Plan) : Views.Edges := ⟨p.testLabel,p.direct⟩
def Plan.plain (p : Plan) := Statement.branch p.condition p.body p.edges.equal

inductive Point where
  | test | left | right | check | order | inc | latch
  deriving Repr, DecidableEq

def Phase.point : Phase → Point
  | .test => .test | .left => .left | .right _ => .right | .check .. => .check
  | .order .. => .order | .increment => .inc | .latch => .latch

structure Path where
  second : String
  check : String
  inc : String
  latch : String
  order : String
  left : Place
  right : Place

def infer? (get : String → Option Statement) (first : String) : Option Path := do
  let .byte _ a ← get first | none
  let .load left := a.action | none
  let .byte _ b ← get a.success | none
  let .load right := b.action | none
  let .branch _ inc order ← get b.success | none
  let .assign _ _ latch ← get inc | none
  return ⟨a.success,b.success,inc,latch,order,left,right⟩

def Path.label (path : Path) (t : Plan) : Point → String
  | .test => t.testLabel | .left => copy t.body | .right => copy path.second
  | .check => copy path.check | .order => copy path.order | .inc => copy path.inc | .latch => copy path.latch

def load (view index dst : Place) (next : String) :=
  Statement.byte none ⟨⟨view,operand index,.load dst⟩,⟨.omitted,false⟩,next,none⟩

def Path.mismatch (s : Path) (p : Plan) := if p.edges.less = p.edges.greater then p.edges.less else copy s.order

def Path.row (s : Path) (p : Plan) : Point → Statement
  | .test => .branch p.condition (copy p.body) p.edges.equal
  | .left => load p.region.left p.region.index s.left (copy s.second)
  | .right => load p.region.right p.region.index s.right (copy s.check)
  | .check => .branch (.binary .eq (operand s.left) (operand s.right)) (copy s.inc) (s.mismatch p)
  | .order => .branch (.binary .lt (operand s.left) (operand s.right)) p.edges.less p.edges.greater
  | .inc => .assign p.region.index (bump p.region.index) (copy s.latch)
  | .latch => .jump p.testLabel

def Plan.points (p : Plan) : List Point :=
  [.test,.left,.right,.check,.inc,.latch] ++ if p.edges.less = p.edges.greater then [] else [.order]

def Path.entries (s : Path) (p : Plan) := p.points.map fun k => (s.label p k,s.row p k)

end Vive.C.Views.Scan
