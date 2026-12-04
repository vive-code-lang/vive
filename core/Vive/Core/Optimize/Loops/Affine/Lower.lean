-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule

namespace Vive.Core.Loops.Affine

inductive Axis where | row | column deriving BEq, Inhabited

def Axis.count : Axis → String | .row => "aff_rows" | .column => "aff_columns"
def Axis.point : Axis → String | .row => "aff_row" | .column => "aff_column"
def Axis.start (a : Axis) := a.point ++ "_start"
def Axis.stop (a : Axis) := a.point ++ "_stop"

inductive Iterator where
  | full (axis : Axis)
  | tiles (axis : Axis)
  | withinTile (axis : Axis)

def Plan.iterators (plan : Plan p) : List Iterator :=
  match plan.kind with
  -- A strip preserves point order. Expose the full column range so the native
  -- compiler can recognize bulk operations and choose a vector width.
  | .strip => (if plan.stages[0]!.row.isSome then [.full .row] else []) ++ [.full .column]
  | .interchange => [.full .column,.full .row]
  | .tile => [.tiles .row,.tiles .column,.withinTile .row,.withinTile .column]
  | .fusion => [.full .column]

structure Spelling where
  place : Nat → String
  number : Nat → String
  extent : Nat → String
  separate : Nat → Nat → String

def Index.spell (i : Index) (s : Spelling) (coordinate : Nat → String) : String := Id.run do
  let mut pieces := (i.base.map s.place).toList
  if i.offset != 0 then pieces := pieces ++ [s.number i.offset]
  for t in i.terms do
    let v := coordinate t.axis
    let v := if t.divisor == 1 then v else s!"({v} / {s.number t.divisor})"
    pieces := pieces ++ [if t.scale == 1 then v else s!"({v} * {s.number t.scale})"]
  return if pieces.isEmpty then s.number 0 else "(" ++ String.intercalate " + " pieces ++ ")"

def Plan.columnLimit (plan : Plan proc) (s : Spelling) (row : String) : String :=
  ((plan.dimensions[1]?).bind (·.dependent)).elim Axis.column.count (fun i => i.spell s (fun _ => row))

private def extentChecks (s : Spelling) (a : Access) : List String := Id.run do
  let base := a.address.offset + a.width
  let extent := s.extent a.view
  let mut remaining := s!"({extent} - {s.number base})"
  let mut checks := [s!"{extent} >= {s.number base}"]
  if let some home := a.address.base then
    checks := checks ++ [s!"{s.place home} <= {remaining}"]
    remaining := s!"({remaining} - {s.place home})"
  for (axis,stride,divisor) in [(Axis.row,a.address.row,a.address.rowDivisor),
                                (Axis.column,a.address.column,a.address.columnDivisor)] do
    if stride > 0 then
      let last := s!"({axis.count} - {s.number 1})"
      let last := if divisor == 1 then last else s!"({last} / {s.number divisor})"
      let rate := s.number stride
      checks := checks ++ [s!"{last} <= {remaining} / {rate}"]
      remaining := s!"({remaining} - {last} * {rate})"
  return checks

/-- Each inequality precedes the arithmetic that depends on it. Thus the
    guard cannot wrap or divide by zero even on an adversarial input. -/
def Plan.guards (p : Plan proc) (s : Spelling) : List String := Id.run do
  let first := p.stages[0]!
  let mut tests := [s!"{s.place (first.row.getD first.column)} == {s.number 0}"]
  for (axis,arg,cap) in [(Axis.row,p.rows,p.caps.rows),(Axis.column,p.columns,p.caps.columns)] do
    unless arg matches .lit _ do tests := tests ++ [s!"{axis.count} > {s.number 0}"]
    if let some n := cap then
      let known : Bool := match arg with | .lit k => k.toNat ≤ n | _ => false
      unless known do
        tests := tests ++ [s!"{axis.count} <= {s.number n}"]
  if (p.dimensions[1]?).any (·.dependent.isSome) then
    tests := tests ++ [s!"{p.columnLimit s ("(aff_rows - " ++ s.number 1 ++ ")")} > {s.number 0}"]
  for stage in p.stages do
    let scheduled := if stage.row.isSome then 2 else 1
    for dim in stage.dimensions.extract scheduled stage.dimensions.size do
      if let .reg home := dim.limit then
        tests := tests ++ [s!"{s.place home} > {s.number 0}"]
        if let some cap := dim.maximum then tests := tests ++ [s!"{s.place home} <= {s.number cap}"]
  for (i,n) in p.constants do tests := tests ++ [s!"{s.place i} == {s.number n.toNat}"]
  for (a,b) in p.disjoint do tests := tests ++ [s.separate a b]
  for stage in p.stages do
    for a in stage.accesses do tests := tests ++ extentChecks s a
  return tests.eraseDups

end Vive.Core.Loops.Affine
