-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Expressions
import Vive.C.Views.Preheader.Model

/-! Execute a versioned loop at each comparison. An entry includes the
preheader and, when selected, its automatic initializers. A backedge
includes the ordered updates and the increment of the for index before
the next comparison. Each pointer and descriptor belongs to the
surrounding function. Each automatic variable has its own slot. -/
namespace Vive.C.Mapped.Body

def Gate.distance (start limit : UInt64) := if limit > start then limit-start else 0

def Walk.params (w : Walk) : Scalar.Ordered.CountParams :=
  ⟨w.down,w.step,w.post && w.down,if w.post then w.step else 0,w.relation,w.post⟩

def Walk.span (w : Walk) (lo count len : UInt64) : Scalar.Ordered.Span.Arguments :=
  ⟨count,len,1,lo,false,1,false,0,w.down,w.step⟩

structure LoopHelpers where
  count : UInt64 → UInt64 → Walk → Option Scalar.Ordered.Runtime.Outcome
  span : Scalar.Ordered.Span.Arguments → Option Bool

def LoopHelpers.of (h : Views.Preheader.Helpers) : LoopHelpers :=
  ⟨fun a b w => h.count a b w.params, h.span⟩

def LoopHelpers.standard := LoopHelpers.of Views.Preheader.standard

def Gate.count (g : Gate) (h : LoopHelpers) (lo hi : UInt64) : Option (Option UInt64) := do
  match g.window with
  | .capacity _ => return some (distance lo hi)
  | .stride w =>
    let result ← h.count lo hi w
    if result.admitted then return some (← result.value)
    return none

def Gate.check (g : Gate) (h : LoopHelpers) (s : Cells) (lo hi count : UInt64) (slot : Nat) : Option Bool := do
  let .sequence v ← s slot | none
  match g.window with
  | .capacity scale => return decide (hi ≤ v.count / scale)
  | .stride w => h.span (w.span lo count v.count)

def Gate.select (g : Gate) (s : Cells) (h : LoopHelpers := .standard) : Option (Option UInt64) := do
  let limit ← word s g.limit
  let start ← word s (.reg g.counter)
  let some laps ← g.count h start limit | return none
  if laps < g.minimum then return none
  guard (g.scale != 0)
  return if ← Views.Preheader.every (g.check h s start limit laps) g.views then some laps else none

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
    (h : Scalar.Helpers) (loops : LoopHelpers := .standard) : Option Point := do
  if entry then
    match ← r.gate.select s loops with
    | none => r.slow.run m s
    | some count => r.fast.run m (← seed h vs s count r.iteration)
  else r.fast.run m (← increment h vs s r.iteration)

end Vive.C.Mapped.Body
