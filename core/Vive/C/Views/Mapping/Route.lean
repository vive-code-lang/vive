-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Copy.Bytes
import Vive.C.Views.Worker.Dispatch
import Vive.C.Views.Worker.Route
import Vive.C.Statement

/-! The scalar loop reads one whole element, advances its input cursor,
    calls the mapper and stores the result in the output layout. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)
open Counted (operand constant)

def readName (vars : Vars) (s : Slots) (v : String) := (word? vars (.name v)).bind (readWord s)

def maskedByte (p : Place) := Expr.binary .band (.cast .u32 (operand p)) (.cast .u32 (constant 255))

structure Route where
  origin : Nat
  sample : Place
  site : Call.Site
  result : Place
  checked : Bool
  deriving Repr, DecidableEq

def Route.label (r : Route) (i : Nat) := C.label (r.origin+i)
def Route.bound (r : Route) (p : Plan) := if r.checked then some p.target.maxValue else none

def Plan.extra (p : Plan) := if p.binding.captured.isSome then 1 else 0
def Plan.call (p : Plan) := 3 + p.extra

def propose (p : Plan) (w : Worker) : Option Route := do
  let first ← (p.fallback.drop 1).toNat?
  let .call site ← w.fetch (C.label (first+p.call)) | none
  let .assign result _ _ ← w.fetch p.exit | none
  let checked ← match w.fetch site.yes with
    | some (.byte test _) => some test.isSome
    | some (.packed t) => some t.refusal.isSome
    | _ => none
  return ⟨first,.name p.binding.sample,site,result,checked⟩

def Range.dst (g : Range) := (g.target != g.source).toNat

/-- A map may write its input or use a second descriptor. -/
structure Layout (w : Worker) (r : Route) (g : Range) : Prop where
  args : g.dst+2 ≤ w.params.length
  space : w.params.length+3 < w.vars.length
  input : view? w.vars (.name g.source) = some 0
  output : view? w.vars (.name g.target) true = some g.dst
  size : word? w.vars (.name g.size) = some w.params.length
  read : word? w.vars (.name g.read) = some (w.params.length+1)
  written : word? w.vars (.name g.written) = some (w.params.length+2)
  sample : word? w.vars r.sample = some (w.params.length+3)
  result : word? w.vars r.result = some (w.params.length-1)
  reserved : w.vars.all fun v => v.name != "elements" && v.name != "vv_copy_disjoint"

def layout? (w : Worker) (r : Route) (g : Range) : Option (PLift (Layout w r g)) := do
  let n := w.params.length
  if h : g.dst+2 ≤ n ∧ n+3 < w.vars.length then
    if a : view? w.vars (.name g.source) = some 0 ∧ view? w.vars (.name g.target) true = some g.dst then
      if b : word? w.vars (.name g.size) = some n ∧ word? w.vars (.name g.read) = some (n+1) ∧
          word? w.vars (.name g.written) = some (n+2) then
        if c : word? w.vars r.sample = some (n+3) ∧ word? w.vars r.result = some (n-1) ∧
            w.vars.all (fun v => v.name != "elements" && v.name != "vv_copy_disjoint") then
          return ⟨⟨h.1,h.2,a.1,a.2,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2⟩⟩
  none

end Vive.C.Views.Mapping
