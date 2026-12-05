-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Values

/-! S-FRAME-001. Explicit place calls evaluate window positions and
    lengths before preparing any loan. A coordinate followed by a
    possible edit needs a stable value. Repeated bounds with no edit
    between them use the same saved place for separation checking. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Surface.Frame (CallOperand ScalarRead)
open Surface (Expr)

inductive Operand where
  | place (name : String)
  | window (root : String) (start count : Bound)
  | resident (root : String) (index : Expr) (fields : List String)

def Operand.source : Operand → CallOperand
  | .place name => .place name
  | .resident root i path => .resident root i path
  | .window root a b => .window root a.value b.value

def coordinates : CallOperand → List Expr
  | .place _ => []
  | .resident _ i _ => [i]
  | .window _ a b => [a, b]

def mayEdit (args : List CallOperand) := (args.flatMap coordinates).any mayWrite

def schedule : List CallOperand → Bool × List Operand
  | [] => (false, [])
  | .place n :: xs =>
    let rest := schedule xs
    (rest.1, .place n :: rest.2)
  | .resident root i path :: xs =>
    let rest := schedule xs
    (mayWrite i || rest.1, .resident root i path :: rest.2)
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

private def Bound.eval (b : Bound) := b.evaluate (word b.value)

private def readAll (saved : Saved) : (xs : List Operand) → Read ({rows : List Row // rows.map Row.syntax = xs.map Operand.source} × Saved)
  | [] => pure (⟨[],rfl⟩, saved)
  | .resident .. :: _ => throw "indexed call needs an editor"
  | .place p :: xs => do
    let (rest,next) ← readAll saved xs
    return (⟨.place p :: rest.val, by simp [rest.property,Operand.source,Row.syntax]⟩,next)
  | .window root start count :: xs => do
    let (a,next) ← start.eval saved
    let (b,next) ← count.eval next
    let (rest,next) ← readAll next xs
    return (⟨.window root a.val b.val :: rest.val, by
      simp [rest.property,a.property,b.property,Operand.source,Row.syntax]⟩,next)

def arguments (args : List CallOperand) (formals : List String) : Read {r : Rows // r.written = args ∧ r.formals = formals} := do
  let (written,next) ← readAll {} (schedule args).2
  consumes next.reads.toList
  match supplied : forwarded written.val (formals.map Row.place) (key ∘ Row.syntax) with
  | .error e => throw e
  | .ok actual =>
    have origin : Forward key args (formals.map CallOperand.place) (actual.map Row.syntax) := by
      have same := Forward.map (f := Row.syntax) (forwarded_iff.mp supplied)
      rwa [written.property,(schedule_exact args).2,List.map_map] at same
    return ⟨⟨args,formals,actual,origin⟩,rfl,rfl⟩

end Vive.Compiler.Correspondence.Framed.Windows

