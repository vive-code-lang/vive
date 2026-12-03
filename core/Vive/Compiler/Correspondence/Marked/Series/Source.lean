-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Visits

/-! A match after a completed one has its own proof. At the boundary
the source transfers the original names with their current values,
after settling all locally acquired owners. The final piece includes
the remaining statements. Joining the pieces gives the source body. -/
namespace Vive.Compiler.Correspondence.Marked.Series
open Core Body

private def target : Surface.Stmt → Option String
  | .matchValue _ (.call n _) _ => some n.text
  | _ => none

private def pair (a b : Surface.Stmt) := (target a).filter (fun n => target b == some n)

def pieces : List Surface.Stmt → List (List Surface.Stmt)
  | a :: b :: rest => if (pair a b).isSome then [a] :: pieces (b :: rest) else [a :: b :: rest]
  | rest => [rest]

theorem pieces_exact (xs : List Surface.Stmt) : (pieces xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => simp [pieces]
    | cons b rest =>
      rw [pieces]
      split <;> simp [ih]

def candidate (c : Expression.Source) : Option String := do
  let .function fn := c.fn.decl.value | none
  let .statements stmts := fn.body | none
  pair (← stmts[0]?) (← stmts[1]?)

private def shape (c : Expression.Source) (frame : Body.Interface) (records : List Record) : Result Body.State := do
  let mut result : Body.State := {records}
  for arg in frame.params do
    unless c.types.isScalar arg.ty && arg.width == 1 do throw "requires scalar arguments between matches"
    result := result.bind arg.token (.atom (.input arg.slot))
  return result

def read (c : Expression.Source) (records : List Record) : Result (List Body.Procedure) := do
  let .function fn := c.fn.decl.value | throw "requires a function"
  let .statements stmts := fn.body | throw "requires a statement body"
  let frame ← Body.interface c
  let original ← shape c frame records
  let ps := frame.params.reverse.map fun p => Placement.home p.slot
  let continued ← original.restore ps
  let groups := pieces stmts.toList
  return groups.zipIdx.map fun (xs,i) =>
    let start := if i == 0 then {records} else continued
    let work := do
      if i == 0 then entry c frame
      block c xs
      if i+1 < groups.length then handoff original ps
    Body.Procedure.mk frame.ports (work.run start fun _ _ => .unsupported "missing return from final match")

end Vive.Compiler.Correspondence.Marked.Series
