-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Tiling.Limits
import Vive.C.Views.Tiling.Span

/-! Read a single row of a tiled C loop. Body transfers advance to
    the immediate next statement, including explicit jumps to a
    following empty label. The row's entries are numbered in order
    for comparison with the selected source graph. -/
namespace Vive.C.Views.Tiling
open Scalar (Expr Place Tokens)
open Counted (Loop Statement operand constant)

structure Strip where
  loop : Loop
  width : UInt64
  limits : List Limit
  guard_ : Expr
  labels : List String
  deriving DecidableEq, Repr

private def consume (text : String) (ts : Tokens) : Option Tokens := do
  let items ← Scalar.Lexer.tokenize text
  guard (ts.take items.length == items)
  return ts.drop items.length

private def header (ts : Tokens) : Option (UInt64 × Tokens) := do
  let ts ← consume "for (uint64_t aff_column_start = 0, aff_column_stop; aff_column_start < aff_columns; aff_column_start = aff_column_stop) { aff_column_stop = aff_columns - aff_column_start <" ts
  let .number width :: ts := ts | none
  guard (0 < width && width < 2^31)
  let .number same :: ts ← consume "? aff_columns : aff_column_start +" ts | none
  guard (same == width)
  let ts ← consume "; for (uint64_t aff_column = aff_column_start; aff_column < aff_column_stop; ++aff_column) {" ts
  return (width.toUInt64,ts)

private def assignment (ts : Tokens) : Option (Place × Expr × Tokens) := do
  let (.outer dst,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (expr,.symbol ";" :: rest) ← Scalar.Parser.expression {} ts | none
  return (dst,expr,rest)

private def success : Statement → Option String
  | .assign _ _ label => some label
  | .byte none t => if t.failure.isNone then some t.success else none
  | .packed t => if t.refusal.isNone then some t.success else none
  | _ => none

private def point (ts : Tokens) : Option (Statement × Option String × Tokens) := do
  if let some (op,.name label :: .symbol ":" :: .symbol ";" :: rest) := Statement.parse ts then
    guard (success op == some label)
    return (op,some label,rest)
  let (dst,expr,rest) ← assignment ts
  return (.assign dst expr "",none,rest)

private def body : Nat → Tokens → Option (List Statement × List String × Tokens)
  | _,.symbol "}" :: .symbol "}" :: rest => some ([],[],rest)
  | k+1,ts => do
    let (op,mark,rest) ← point ts
    let (tail,labels,ts) ← body k rest
    return (op::tail,mark.toList ++ labels,ts)
  | _,_ => none

private def rows (other : String) (base : Nat) (ops : List Statement) : String × String × Counted.Rows :=
  let label := fun i : Nat => "@" ++ other ++ "_tile_" ++ toString (base+i)
  let next := label (ops.length+2)
  let head := (label 0,Statement.jump (label 1))
  let middle := ops.zipIdx.map fun (op,j) => (label (j+1),op.labels (fun _ => label (j+2)))
  (label 0,next,head :: middle ++ [(label (ops.length+1),Statement.jump next)])

def Strip.parse (ts : Tokens) : Option (Strip × Tokens) := do
  let .symbol "{" :: .name "const" :: .name "uint64_t" :: .name "aff_rows" :: .symbol "=" :: ts := ts | none
  let (one,.symbol "," :: .name "aff_columns" :: .symbol "=" :: ts) ← Ordered.constant ts | none
  guard (one == 1)
  let (.load (.outer until_),.symbol ";" :: .name "if" :: .symbol "(" :: ts) ← Scalar.Parser.expression {} ts | none
  let (cond_,.symbol ")" :: .symbol "{" :: rest) ← Scalar.Parser.expression {} ts | none
  let limits := limits? cond_
  let (width,ts) ← header rest
  let (idx,.load (.outer (.name "aff_column")),ts) ← assignment ts | none
  let (ops,labels,ts) ← body ts.length ts
  let (same,.load (.outer (.name "aff_columns")),ts) ← assignment ts | none
  guard (same == idx && cond_ == expected idx limits)
  let (exit,.symbol "}" :: .symbol "}" :: tail) ← Scalar.Parser.jump ts | none
  let .name other :: .symbol ":" :: _ := tail | none
  let base ← (other.drop 1).toNat?
  let (first,next,body_) := rows other base ops
  let m := Expr.cond (.binary .gt (operand until_) (operand idx)) (.binary .sub (operand until_) (operand idx)) (.literal .int 0)
  let gate : Ordered := ⟨m,1,UInt64.size.pred.toUInt64,first,other⟩
  let loop := Loop.mk gate idx until_ none body_ next exit
  return (⟨loop,width,limits,cond_,labels⟩,tail)

end Vive.C.Views.Tiling
