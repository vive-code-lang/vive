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

def finish (h : Heap) (r : Reply) : TupleResult :=
  if w.call.status.accepts r.status then
    match w.staged.mapM r.locals with
    | none => .undefined
    | some values =>
      TupleAdapter.publish w.byValue (w.destinations h) r.after_ (values.map fun v => (v.toNat : Int))
  else w.refusal r.after_

def run (rt : Views.Helpers) (h : Heap) (worker : Worker) (caller : Store) : TupleResult :=
  match evaluate w.footprints rt h w.checks.sequence with
  | none => .undefined
  | some false => w.refusal caller
  | some true => w.finish h (w.invoke h worker caller)

end Wrapper
end Vive.C.Mapped
