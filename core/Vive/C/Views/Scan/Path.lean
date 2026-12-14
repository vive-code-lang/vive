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
  | test | bind | left | right | check | order | advance | inc | latch
  deriving Repr, DecidableEq

def Phase.point : Phase → Point
  | .bind => .bind | .advance => .advance
  | .test => .test | .left => .left | .right _ => .right | .check .. => .check
  | .order .. => .order | .increment => .inc | .latch => .latch

private def follow? (get : String → Option Statement) (l : String) : Option (Option String × Option String × Statement) := do
  match ← get l with
  | .jump next => return (some next,none,← get next)
  | .branch _ yes no => return (some yes,some no,← get yes)
  | row => return (none,none,row)

def infer? (get : String → Option Statement) (first : String) : Option Path := do
  let (loadAfter,none,.byte _ a) ← follow? get first | none
  let .load left := a.action | none
  let .byte _ b ← get a.success | none
  let .load right := b.action | none
  let .branch _ inc order ← get b.success | none
  let (incAfter,overflow,.assign _ _ latch) ← follow? get inc | none
  return ⟨a.success,b.success,inc,latch,order,left,right,a.failure,b.failure,loadAfter,incAfter,overflow⟩

def Path.label (path : Path) (t : Plan) : Point → String
  | .test => t.testLabel | .bind => copy t.body | .advance => copy path.inc
  | .left => copy (t.loadAfter.getD t.body) | .right => copy path.second
  | .check => copy path.check | .order => copy path.order
  | .inc => copy (t.incAfter.getD path.inc) | .latch => copy path.latch

def load (view index dst : Place) (next : String) (no : Option String) :=
  let op : Transfer.Operands := ⟨view,operand index,.load dst⟩
  Statement.byte (no.map fun _ => op.room) ⟨op,⟨if no.isSome then .checked else .omitted,false⟩,next,no⟩

def Path.mismatch (s : Path) (p : Plan) := if p.edges.less = p.edges.greater then p.edges.less else copy s.order

def Path.row (s : Path) (p : Plan) : Point → Statement
  | .test => .branch p.condition (s.label p p.enter.point) p.edges.equal
  | .bind => .jump (s.label p .left)
  | .advance => match s.overflow with
    | none => .jump (s.label p .inc)
    | some no => .branch (.binary .le (operand p.region.index) (constant (UInt64.size-2).toUInt64)) (s.label p .inc) no
  | .left => load p.region.left p.region.index s.left (copy s.second) s.firstNo
  | .right => load p.region.right p.region.index s.right (copy s.check) s.secondNo
  | .check => .branch (.binary .eq (operand s.left) (operand s.right)) (s.label p p.step.point) (s.mismatch p)
  | .order => .branch (.binary .lt (operand s.left) (operand s.right)) p.edges.less p.edges.greater
  | .inc => .assign p.region.index (bump p.region.index) (copy s.latch)
  | .latch => .jump p.testLabel

def Plan.points (p : Plan) : List Point :=
  [.test,.left,.right,.check,.inc,.latch] ++
    (if p.loadAfter.isSome then [.bind] else []) ++ (if p.incAfter.isSome then [.advance] else []) ++
    if p.edges.less = p.edges.greater then [] else [.order]

def Path.entries (s : Path) (p : Plan) := p.points.map fun k => (s.label p k,s.row p k)

end Vive.C.Views.Scan
