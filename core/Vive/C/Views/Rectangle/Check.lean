-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Model
import Vive.C.Views.Rectangle.Rule

/-! Align the two-dimensional traversal with the outer and
    inner residual loops. The symbolic point must leave its
    row cursor alone and advance the column cursor by one. -/
namespace Vive.C.Views.Rectangle
open Counted (operand constant)

def gate (slot limit : Scalar.Place) (body exit : String) :=
  Block.branch (.binary .lt (Counted.operand slot) (Counted.operand limit)) body exit
def bump (slot : Scalar.Place) (label : String) :=
  Block.assign slot (.binary .add (Counted.operand slot) (constant 1)) label

def Route.shape (r : Route find w p) :=
  w.fetch p.fallback = some (gate p.outer p.rows r.reset p.exit) ∧
  w.fetch r.reset = some (.assign p.inner (constant 0) r.header) ∧
  w.fetch r.header = some (gate p.inner p.cols r.entry r.update) ∧
  w.fetch r.update = some (bump p.outer r.back) ∧ w.fetch r.back = some (.jump p.fallback) ∧ r.body.last = r.header
instance : Decidable (Route.shape r) := by unfold Route.shape; infer_instance

structure Check (find : Program.Resolver) (w : Worker) (p : Plan) where
  route : Route find w p
  found : route? find w p = some route
  labels : route.shape
  i : Nat
  k : Nat
  outer : target p w.vars p.outer = some i
  inner : target p w.vars p.inner = some k
  distinct : i ≠ k
  out : Context
  code : Span p route.body (Context.start i k) out
  row_ : out.slots.lookup i = some row
  next_ : out.slots.lookup k = some next
  writes : out.edit.isSome → p.output.isSome
  injective : controlled p
  order : p.order.positive
  clean : w.vars.all (fun v => !(v.name.startsWith "aff_"))

def check? (find : Program.Resolver) (w : Worker) (p : Plan) : Option (Check find w p) := do
  let ⟨r,picked⟩ ← (route? find w p).attach
  let ⟨i,outer⟩ ← (target p w.vars p.outer).attach
  let ⟨k,inner⟩ ← (target p w.vars p.inner).attach
  if shape : r.shape ∧ i ≠ k then
    let ⟨out,code⟩ ← span? p r.body (Context.start i k)
    if ok : out.slots.lookup i = some row ∧ out.slots.lookup k = some next ∧ (out.edit.isSome → p.output.isSome) ∧
        controlled p ∧ p.order.positive ∧ w.vars.all (fun v => !(v.name.startsWith "aff_")) then
      let ⟨row_,next_,writes,injective,order,clean⟩ := ok
      return ⟨r,picked,shape.1,i,k,outer,inner,shape.2,out,code,row_,next_,writes,injective,order,clean⟩
  none

end Vive.C.Views.Rectangle
