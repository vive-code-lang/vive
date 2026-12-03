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
  slots : Std.HashMap String (String × String) := {}
  reads : Array ScalarRead := #[]

private def Bound.eval (b : Bound) (saved : Saved) : Read ({c : Coordinate // c.expr = b.value} × Saved) := do
  let site := b.value.site
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let first ← checkpoint site
  let src ← word b.value
  let ready ← checkpoint site
  let cache := if mayWrite b.value then {} else saved.slots
  let start := (← get).program.commands.size
  let copy := b.later && src.toNat?.isNone
  if copy then
    if let some (prior,at_) := cache[src]? then
      return (⟨⟨b.value,scope,src,prior,first,ready,at_⟩,rfl⟩,saved)
  let dst ← if copy then do
      let tmp ← temporary
      effect site "set" [tmp, src]
      pure tmp
    else pure src
  let seen := saved.reads.push {place := src, saved := dst, start}
  let slots := if copy then cache.insert src (dst,ready) else cache
  return (⟨⟨b.value,scope,src,dst,first,ready,ready⟩,rfl⟩,⟨slots,seen⟩)

private def readAll (saved : Saved) : (xs : List Operand) → Read ({rows : List Row // rows.map Row.syntax = xs.map Operand.source} × Saved)
  | [] => pure (⟨[],rfl⟩, saved)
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
