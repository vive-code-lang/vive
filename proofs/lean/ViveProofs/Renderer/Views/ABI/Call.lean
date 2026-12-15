-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Caller
import Vive.C.Views.Worker.Program
import Vive.C.Objects.Public.Admission
import Vive.C.Views.Runtime.Expected
import Vive.C.Export

/-! Interpret the parsed public function, including the actual guards
    from its runtime header and the call to the selected mixed worker.
    The caller's word objects see only the final publication. Worker
    edits use the shared heap during the call. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.C Views Views.Public

inductive Reply where
  | flag (success : Bool)
  | record (success : Bool) (fields : List UInt64)
  | refused (fields : List UInt64)
  deriving Repr, DecidableEq

inductive Result where
  | running
  | undefined
  | returned (value : Reply) (heap : Heap)

def decline (w : Wrapper) := if w.byValue then Reply.record false (List.replicate w.outputs.length 0) else .flag false

def accept (w : Wrapper) (h : Caller) (outputs : List UInt64) (m : Heap) : Result :=
  if w.byValue then .returned (.record true outputs) m else
    match publish h outputs m with
    | some after => .returned (.flag true) after
    | none => .undefined

def staged (w : Wrapper) (slots : Slots) : Option (List UInt64) :=
  (List.range w.outputs.length).mapM fun i => readWord slots (w.inputs.length+i)

def refusalReply (w : Wrapper) (words : List UInt64) : Reply :=
  match w.errors with
  | none => decline w
  | some indices => .refused (indices.map fun index => index.elim 0 fun i => words[i-w.inputs.length]!)

def reject (w : Wrapper) (slots : Slots) (heap : Heap) : Result :=
  match w.errors with
  | none => .returned (decline w) heap
  | some indices =>
    match indices.mapM (fun index => index.elim (some 0) (readWord slots)) with
    | none => .undefined
    | some values => .returned (.refused values) heap

def finish (w : Wrapper) (h : Caller) : Views.Status → Result
  | .returned ok slots m =>
    if w.status.accepts (if ok then 1 else 0) then
      match staged w slots with
      | none => .undefined
      | some words => accept w h words m
    else reject w slots m
  | .undefined => .undefined
  | .running _ => .running

def invoke (w : Wrapper) (texts : List String) (fuel : Nat) (h : Caller) (heap : Heap)
    (host : Vive.C.ByteIO.Host := Vive.C.Views.Packed.portable) : Views.Status :=
  let idx := Views.Program.index texts
  let find := idx.get Callable.name
  match find w.target with
  | some f =>
    if f.worker.params.map Variable.mode = w.modes then
      Views.Program.launch find (some f) fuel (h.actuals w.outputs.length) heap host
    else .undefined
  | none => .undefined

def Caller.scalarValue (h : Caller) (i : Nat) :=
  match h.inputs[i]? with
  | some (.word n) => n
  | _ => 0

def Caller.scalars (h : Caller) : Objects.Public.Arguments :=
  Array.ofFn (n := h.inputs.length) fun i => .number (h.scalarValue i)

def Caller.inBounds (h : Caller) (bounds : List (Nat × Objects.Test)) :=
  Objects.Public.inBounds bounds h.scalars

def Caller.domains (h : Caller) (q : Vive.Core.Proc) :=
  ∀ r ∈ q.args.zipIdx, r.1.live → ∀ t ∈ r.1.ty.intDomain?, t.contains (t.rep.decode (h.scalarValue r.2))

def call (texts : List String) (w : Wrapper) (helpers : Helpers) (fuel : Nat) (h : Caller) (heap : Heap)
    (host : Vive.C.ByteIO.Host := Vive.C.Views.Packed.portable) (control := true) : Result :=
  if w.permits control && h.inBounds w.bounds && allowed h.addresses w.grouped w.tests helpers then finish w h (invoke w texts fuel h heap host)
  else .returned (decline w) heap

def run (product : Export) (clang : Bool) (header : String) (macros : Scalar.Helpers)
    (fuel : Nat) (h : Caller) (heap : Heap)
    (host : Vive.C.ByteIO.Host := Vive.C.Views.Packed.portable) (control := true) : Result :=
  let texts := product.unit.definitions
  match (Public.lastDefinition texts).bind Public.Parser.parse,Views.Runtime.Parser.library clang header with
  | some w,some lib => call texts w (lib.link macros) fuel h heap host control
  | _,_ => .undefined

end ViveProofs.Renderer.Views.ABI
