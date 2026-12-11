-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Copy.Model
import Vive.C.Views.Worker.Route
import Vive.C.Views.Worker.Dispatch
import Vive.C.Statement

/-! A byte identity map has one scalar residual loop. Recover its
    scratch cells and its element call, then check the actual rows,
    object bindings, callee and publication suffix. -/
namespace Vive.C.Views.Copy
open Scalar (Place Expr)
open Counted (constant operand bump)

structure Route where
  origin : Nat
  scratch : Scratch
  site : Call.Site
  result : Place
  deriving Repr, DecidableEq

def Route.label (r : Route) (n : Nat) := C.label (r.origin+n)

def octet (p : Place) := Expr.binary .band (.cast .u32 (operand p)) (.cast .u32 (constant 255))

def Route.row (r : Route) (p : Plan) : Nat → Block
  | 0 => .branch (.binary .lt (operand (.name p.read)) (operand (.name p.size))) (r.label 1) p.exit
  | 1 => .assign r.scratch.sample (constant 0) (r.label 2)
  | 2 => .byte none ⟨⟨.name p.source,operand (.name p.read),.load r.scratch.element⟩,⟨.omitted,false⟩,r.label 3,none⟩
  | 3 => .assign r.scratch.element (operand r.scratch.element) (r.label 4)
  | 4 => .assign r.scratch.sample (operand r.scratch.element) (r.label 5)
  | 5 => .assign (.name p.read) (bump (.name p.read)) (r.label 6)
  | 6 => .call r.site
  | 7 => .jump (r.label 8)
  | 8 => .assign r.scratch.element (operand r.scratch.element) (r.label 9)
  | 9 => .assign r.scratch.element (octet r.scratch.element) (r.label 10)
  | 10 => .byte none ⟨⟨.name p.target,operand (.name p.written),.store (operand r.scratch.element)⟩,⟨.omitted,false⟩,r.label 11,none⟩
  | 11 => .assign (.name p.written) (bump (.name p.written)) (r.label 12)
  | 12 => .jump p.fallback
  | 13 => .assign r.result (operand (.name p.written)) (r.label 14)
  | _ => .ret true

def Route.path (r : Route) (w : Worker) (p : Plan) :=
  p.fallback = r.label 0 ∧ p.exit = r.label 13 ∧
    ∀ i ∈ List.range 15, w.fetch (r.label i) = some (r.row p i)

instance : Decidable (Route.path r w p) := by unfold Route.path; infer_instance

/-- Local indices are relative to the first automatic variable.
    The descriptors live in the first two parameter positions. -/
structure Layout (w : Worker) (r : Route) (t : Plan) : Prop where
  args : 3 ≤ w.params.length
  space : w.params.length+6 < w.vars.length
  input : view? w.vars (.name t.source) = some 0
  output : view? w.vars (.name t.target) true = some 1
  size : word? w.vars (.name t.size) = some w.params.length
  read : word? w.vars (.name t.read) = some (w.params.length+3)
  written : word? w.vars (.name t.written) = some (w.params.length+4)
  sample : word? w.vars r.scratch.sample = some (w.params.length+5)
  element : word? w.vars r.scratch.element = some (w.params.length+6)
  result : word? w.vars r.result = some (w.params.length-1)
  reserved : w.vars.all fun v => v.name != "elements" && v.name != "vv_copy_disjoint"

def layout? (w : Worker) (r : Route) (p : Plan) : Option (PLift (Layout w r p)) := do
  let n := w.params.length
  if h : 3 ≤ n ∧ n+6 < w.vars.length then
    if a : view? w.vars (.name p.source) = some 0 ∧ view? w.vars (.name p.target) true = some 1 then
      if b : word? w.vars (.name p.size) = some n ∧ word? w.vars (.name p.read) = some (n+3) ∧
          word? w.vars (.name p.written) = some (n+4) then
        if c : word? w.vars r.scratch.sample = some (n+5) ∧ word? w.vars r.scratch.element = some (n+6) ∧
            word? w.vars r.result = some (n-1) ∧ w.vars.all (fun v => v.name != "elements" && v.name != "vv_copy_disjoint") then
          return ⟨⟨h.1,h.2,a.1,a.2,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2.1,c.2.2.2⟩⟩
  none

def sampleArg (n : Nat) : Call.Route := ⟨n+5,false,none⟩

def passThrough (w : Worker) (r : Route) (c : Callable) :=
  r.site.preflight = none ∧ r.site.yes = r.label 7 ∧ r.site.routes w.vars c.worker.params = some [sampleArg w.params.length] ∧
    c.forward.isNone ∧ c.worker.fetch c.worker.entry = some (.ret true)

instance : Decidable (passThrough w r c) := by unfold passThrough; infer_instance

structure Check (find : Program.Resolver) (w : Worker) (p : Plan) where
  route : Route
  path : route.path w p
  layout : Layout w route p
  helper : Callable
  found : find route.site.symbol = some helper
  identity : passThrough w route helper

private def propose (w : Worker) (p : Plan) : Option Route := do
  let start ← (p.fallback.drop 1).toNat?
  let .call site ← w.fetch (C.label (start+6)) | none
  let .assign result _ _ ← w.fetch p.exit | none
  return ⟨start,← scratch? p w,site,result⟩

def check? (find : Program.Resolver) (w : Worker) (p : Plan) : Option (Check find w p) := do
  let r ← propose w p
  let layout ← layout? w r p
  if path : r.path w p then
    if found : (find r.site.symbol).isSome then
      let helper := (find r.site.symbol).get found
      if right : passThrough w r helper then
        return ⟨r,path,layout.down,helper,(Option.some_get _).symm,right⟩
  none

end Vive.C.Views.Copy
