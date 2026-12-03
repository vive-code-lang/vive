-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Values

/-! S-FRAME-001. Explicit place calls evaluate window positions and
    lengths before preparing any loan. A coordinate followed by a
    possible edit needs a stable value. Repeated bounds with no edit
    between them use the same saved place for separation checking. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Surface.Frame (CallOperand ScalarRead)
open Surface (Expr)

structure Bound where
  value : Expr
  later : Bool

inductive Operand where
  | place (name : String)
  | window (root : String) (start count : Bound)

def Operand.source : Operand → CallOperand
  | .place name => .place name
  | .window root a b => .window root a.value b.value

def coordinates : CallOperand → List Expr
  | .place _ => []
  | .window _ a b => [a, b]

def mayEdit (args : List CallOperand) := (args.flatMap coordinates).any mayWrite

def schedule : List CallOperand → Bool × List Operand
  | [] => (false, [])
  | .place n :: xs =>
    let rest := schedule xs
    (rest.1, .place n :: rest.2)
  | .window n first count :: xs =>
    let rest := schedule xs
    let after := mayWrite count || rest.1
    (mayWrite first || after, .window n ⟨first, after⟩ ⟨count, rest.1⟩ :: rest.2)

theorem schedule_exact (xs : List CallOperand) :
    (schedule xs).1 = mayEdit xs ∧ (schedule xs).2.map Operand.source = xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => cases x <;> simp [schedule, Operand.source, ih.1, ih.2, mayEdit, coordinates]

/-- A bound's save requirement depends exactly on subsequent
    coordinates, including the length of the same window. -/
theorem scheduled_window (before after : List CallOperand) (root : String) (start count : Expr) :
    (schedule (before ++ .window root start count :: after)).2[before.length]? =
      some (.window root ⟨start, mayWrite count || mayEdit after⟩ ⟨count, mayEdit after⟩) := by
  induction before with
  | nil => simp [schedule, (schedule_exact after).1]
  | cons x xs ih => cases x <;> simpa [schedule] using ih

private structure Saved where
  slots : Std.HashMap String String := {}
  reads : Array ScalarRead := #[]

private def Bound.eval (b : Bound) (saved : Saved) : Read (String × Saved) := do
  let src ← word b.value
  let cache := if mayWrite b.value then {} else saved.slots
  let start := (← get).program.commands.size
  let copy := b.later && src.toNat?.isNone
  if copy then
    if let some prior := cache[src]? then return (prior, saved)
  let dst ← if copy then do
      let tmp ← temporary
      effect b.value.site "set" [tmp, src]
      pure tmp
    else pure src
  let seen := saved.reads.push {place := src, saved := dst, start}
  return (dst, ⟨if copy then cache.insert src dst else cache, seen⟩)

def arguments (args : List CallOperand) : Read (List String) := do
  let mut saved : Saved := {}
  let mut actuals := #[]
  for step in (schedule args).2 do
    match step with
    | .place p => actuals := actuals.push p
    | .window root a b =>
      let (at_, next) ← a.eval saved
      let (length, next) ← b.eval next
      saved := next
      actuals := actuals.push (root ++ "[" ++ at_ ++ "," ++ length ++ "]")
  consumes saved.reads.toList
  return actuals.toList

end Vive.Compiler.Correspondence.Framed.Windows
