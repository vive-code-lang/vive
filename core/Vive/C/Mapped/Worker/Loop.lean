-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Expressions

/-! Execute a versioned loop at each comparison. An entry includes the
preheader and, when selected, its automatic initializers. A backedge
includes the ordered updates and the increment of the for index before
the next comparison. Each pointer and descriptor belongs to the
surrounding function. Each automatic variable has its own slot. -/
namespace Vive.C.Mapped.Body

def Gate.distance (start limit : UInt64) := if limit > start then limit-start else 0

def Gate.fits (limit scale : UInt64) (s : Cells) : List Nat → Option Bool
  | [] => some true
  | i :: more => do
    let .sequence v ← s i | none
    if limit ≤ v.count / scale then fits limit scale s more else return false

def Gate.select (g : Gate) (s : Cells) : Option (Option UInt64) := do
  let limit ← word s (.reg g.limit)
  let laps := distance (← word s (.reg g.counter)) limit
  if laps < g.minimum then return none
  guard (g.scale != 0)
  return if ← Gate.fits limit g.scale s g.views then some laps else none

def Branch.run (b : Branch) (m : Space) (s : Cells) : Option Point := do
  return ⟨if ← b.test.eval m s then b.yes else b.no,s⟩

def writes (h : Scalar.Helpers) (vs : Vars) (s : Cells) : Updates → Option Cells
  | [] => some s
  | (d,e)::more => do
    let n ← e.eval (values vs s) h
    writes h vs (put s d (.word (Core.intWord n.val))) more

def seed (h : Scalar.Helpers) (vs : Vars) (s : Cells) (count : UInt64) : Option Iteration → Option Cells
  | none => some s
  | some it => do
    let s ← writes h vs (put s it.laps (.word count)) it.initial
    return put s it.lap (.word 0)

def increment (h : Scalar.Helpers) (vs : Vars) (s : Cells) : Option Iteration → Option Cells
  | none => some s
  | some it => do
    let s ← writes h vs s it.advance
    return put s it.lap (.word ((← word s (.reg it.lap))+1))

def destinations : Option Iteration → List Nat
  | none => []
  | some it => it.lap :: it.laps :: (it.initial.map Prod.fst ++ it.advance.map Prod.fst)

def Region.execute (r : Region) (entry : Bool) (m : Space) (s : Cells) (vs : Vars)
    (h : Scalar.Helpers) : Option Point := do
  if entry then
    match ← r.gate.select s with
    | none => r.slow.run m s
    | some count => r.fast.run m (← seed h vs s count r.iteration)
  else r.fast.run m (← increment h vs s r.iteration)

end Vive.C.Mapped.Body
