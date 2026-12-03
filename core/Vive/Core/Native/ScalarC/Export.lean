-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Export
import Vive.C.Scalar.Adapter
import Vive.Core.Native.ScalarC

/-! Inspect a public scalar export against the selected Core signature.
    The parsed wrapper names its own worker. Read that definition from
    the same translation unit and check its control flow against the
    selected procedure, including both return paths. -/

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

def tests (i : Nat) (d : IntDomain) : List Expr :=
  let check := fun op bound => Expr.binary op (.cast .wide (.load (.temp i))) (constant bound)
  ((Integer.lowerTest? d).map (check .lt)).toList ++ ((Integer.upperTest? d).map (check .gt)).toList

def preflight (domains : List IntDomain) : List Expr :=
  domains.zipIdx.flatMap fun (d, i) => tests i d

/-- One ordinary scalar output follows the by-value input parameters.
    The first local in the wrapper stages this logical result. -/
structure Signature (proc : CheckedProc) (a : Adapter) (inputs : List IntDomain) (result : Slot) : Prop where
  declared : proc.decl.args.map (·.ty.intDomain?) = inputs.map some ++ [result.ty.intDomain?]
  occupancy : ∀ pair ∈ proc.decl.slots.zipIdx, pair.1.live = decide (pair.2 < inputs.length)
  vacant : proc.decl.locals.all (·.byteSource.isNone)
  types : a.inputs.map Variable.ty = inputs.map (fun d => CType.fixed d.rep)
  domains : ∀ d ∈ inputs, Workers.ValidDomain d
  published : proc.decl.liveOnExit true result
  checks : a.checks = preflight inputs

private def expect (reason : String) {claim : Prop} [Decidable claim] : Result (PLift claim) :=
  if h : claim then .ok ⟨h⟩ else .error reason

private def checkSignature (proc : CheckedProc) (a : Adapter) (inputs : List IntDomain) (result : Slot) :
    Result (PLift (Signature proc a inputs result)) := do
  return ⟨{
    declared := (← expect "expected integer inputs followed by a result").down
    occupancy := (← expect "expected each input live and the result and locals vacant").down
    vacant := (← expect "expected locals without byte initializers").down
    types := (← expect "wrapper input carriers differ from the declared types").down
    domains := (← expect "unrepresentable input domain").down
    published := (← expect "the output must be live on success").down
    checks := (← expect "wrapper preflight differs from the declared input domains").down
  }⟩

structure PublicImage (graph : Checked) (root : String) (unit : C.Export) where
  text : String
  last : unit.unit.definitions.getLast? = some text
  adapter : Adapter
  parsed : Parser.parseAdapter text = some adapter
  named : adapter.name = unit.symbol
  image : Image graph root adapter.target unit.unit
  called : adapter.Calls image.definition.worker
  inputs : List IntDomain
  result : Slot
  destination : image.proc.decl.args[inputs.length]? = some result
  shape : Signature image.proc adapter inputs result

def inspectExport (graph : Checked) (root : String) (unit : C.Export) : Result (PublicImage graph root unit) := do
  match last : unit.unit.definitions.getLast? with
  | none => throw "missing public C definition"
  | some text =>
    match parsed : Parser.parseAdapter text with
    | none => throw "unsupported public scalar C definition"
    | some adapter =>
      let image ← inspectUnit graph root adapter.target unit.unit
      let inputs := image.proc.decl.args.filterMap fun s => if s.live then s.ty.intDomain? else none
      match dst : image.proc.decl.args[inputs.length]? with
      | none => throw "missing scalar output slot"
      | some result =>
        let shape ← checkSignature image.proc adapter inputs result
        return {
          text, last, adapter, parsed, image, inputs, result
          named := (← expect "wrapper name differs from the exported symbol").down
          called := (← expect "wrapper invocation differs from the worker signature").down
          destination := dst
          shape := shape.down
        }

/-- The output of the requested compiler action, paired with the two
    parsed definitions and a typing of the graph they implement. -/
structure PublicCall (graph : Checked) (root : String) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  call : PublicImage graph root product
  typed : ∃ notes, Typing.WellTyped graph root notes

def inspectCall (graph : Checked) (root : String) (action : Result C.Export)
    (types := Typing.certify graph root) : Result (PublicCall graph root action) := do
  match action with
  | .error why => .error why
  | .ok product =>
    let image ← inspectExport graph root product
    let typed ← types.mapError (·.reason)
    return ⟨product, rfl, image, typed.val, typed.property⟩

end Vive.Core.Native.ScalarC
