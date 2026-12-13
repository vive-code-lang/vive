-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Parser
import Vive.C.Mapped.Order
import Vive.C.Scalar.Tuple

/-! Interpret a parsed mapped C wrapper. The selected worker receives
the ordered values, their calling modes and addresses for the staged
locals. Its reply supplies a status, the locals it initialized and
the caller store after its own effects. -/
namespace Vive.C.Mapped
open Scalar (Store TupleAdapter TupleResult)

structure Reply where
  status : Int
  locals : String → Option UInt64
  after_ : Store

abbrev Worker := String → List (Argument × Bool) → List String → Store → Reply

namespace Wrapper
variable (w : Wrapper)

def destinations (h : Heap) := (w.footprints.addresses h).result
def staged := w.call.staged.map Scalar.Variable.name
def invoke (h : Heap) (worker : Worker) (caller : Store) :=
  worker w.call.target (w.arguments h) w.staged caller

def refusal (caller : Store) : TupleResult :=
  .returned false (if w.byValue then some (List.replicate w.head.outputs.length 0) else none) caller

/-- Read only the initialized members. An omitted member is zero. -/
def failure (caller : Store) (read : Nat → Option Int) : TupleResult :=
  match w.errors with
  | none => w.refusal caller
  | some fields =>
    match fields.mapM (fun i => i.elim (some 0) read) with
    | none => .undefined
    | some values => .refused values caller

def stagedWord (r : Reply) (i : Nat) : Option Int := do
  let v ← r.locals (← w.staged[i - w.head.inputs.length]?)
  return (v.toNat : Int)

def finish (h : Heap) (r : Reply) : TupleResult :=
  if w.call.status.accepts r.status then
    match w.staged.mapM r.locals with
    | none => .undefined
    | some values =>
      TupleAdapter.publish w.byValue (w.destinations h) r.after_ (values.map fun v => (v.toNat : Int))
  else w.failure r.after_ (w.stagedWord r)

def run (rt : Views.Helpers) (h : Heap) (worker : Worker) (caller : Store) : TupleResult :=
  match evaluate w.footprints rt h w.checks.sequence with
  | none => .undefined
  | some false => w.refusal caller
  | some true => w.finish h (w.invoke h worker caller)

end Wrapper
end Vive.C.Mapped
