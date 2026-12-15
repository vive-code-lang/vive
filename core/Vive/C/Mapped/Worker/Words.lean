-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Public
import Vive.C.Export

/-! The public tuple parser supplies a worker name and the
ordered input and output parameters. A worker with aggregate
or storage locals projects its final scalar cells to the same
publication step as an ordinary scalar worker. -/
namespace Vive.C.Mapped.Words

open Body (Cells Function)
open Scalar (TupleAdapter TupleResult Destinations Store)

def vacant : Body.Space := ⟨fun _ => 0,fun _ _ => none,fun _ => none⟩

def supplied (xs : List UInt64) : Cells := fun i => xs[i]?.map Body.Datum.word

def calls (a : TupleAdapter) (w : Function) :=
  a.target = w.name ∧ w.params.all (fun p => p.ty == .word) ∧
    w.params.map Body.Variable.pointer = a.inputs.map Scalar.Variable.pointer ++ List.replicate a.count true
instance : Decidable (calls a w) := by unfold calls; infer_instance

def status : Body.State → Scalar.Status
  | .undefined | .trapped => .undefined
  | .running _ s _ => .running ⟨s.label,Body.scalars s.cells⟩
  | .returned ok cells => .returned ok (Body.scalars cells)

def passes (h : Views.Helpers) (dst : Destinations) : Scalar.RangeTest → Bool
  | .valid i => h.valid (Core.ByteRanges.resultAt (dst i))
  | .apart i j => !h.overlap (Core.ByteRanges.resultAt (dst i)) (Core.ByteRanges.resultAt (dst j))

def admit (a : TupleAdapter) (xs : List UInt64) (dst : Destinations) (h : Views.Helpers := .specified) : Option Bool := do
  let inputs := xs.map fun v => (v.toNat : Int)
  return (← Scalar.admitted (a.lookup inputs) a.checks) && a.ranges.all (passes h dst)

abbrev WorkerCall (σ : Type) := Body.Unit → String → Cells → σ → Body.State × σ

def invoke (product : Vive.C.Export) (worker : WorkerCall σ) (xs : List UInt64) (dst : Destinations)
    (caller : Store) (initial : σ) (h : Views.Helpers := .specified) : Option (TupleResult × σ) := do
  let text ← product.unit.definitions.getLast?
  let a ← Scalar.Parser.Tuple.parse text
  let defs := Body.parseUnit product.unit.definitions (Body.products product.unit.declarations)
  let fn ← Body.find defs a.target
  guard (calls a fn)
  if !(← admit a xs dst h) then return (a.refused caller,initial)
  let (out,final) := worker defs a.target (supplied xs) initial
  return (a.finish dst caller (status out),final)

end Vive.C.Mapped.Words
