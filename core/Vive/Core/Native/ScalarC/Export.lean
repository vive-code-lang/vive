-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Export
import Vive.C.Scalar.Adapter.Parser
import Vive.Core.HostEntry.Carrier
import Vive.Core.Native.ScalarC.Unit
import Vive.Core.Typing

/-! Inspect a public scalar export against the selected Core signature.
    The parsed wrapper names its own worker. Read that definition from
    the same translation unit and check its control flow against the
    selected procedure, including both return paths. -/

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

def tests (i : Nat) (d : IntDomain) : List Expr :=
  boundTests d (.load (.temp i))

def preflight (domains : List IntDomain) : List Expr :=
  domains.zipIdx.flatMap fun (d, i) => tests i d

private abbrev Initial (proc : CheckedProc) (width : Nat) :=
  ∀ pair ∈ proc.decl.slots.zipIdx, pair.1.live = decide (pair.2 < width)

private instance (proc width) : Decidable (Initial proc width) := by unfold Initial; infer_instance

/-- One ordinary scalar output follows the by-value input parameters.
    The first local in the wrapper stages this logical result. -/
structure Signature (proc : CheckedProc) (a : Adapter) (inputs : List IntDomain) (result : Slot) : Prop where
  declared : proc.decl.args.map (·.ty.intDomain?) = inputs.map some ++ [result.ty.intDomain?]
  scalars : ¬proc.decl.args.any Slot.hostEdit
  occupancy : Initial proc inputs.length
  vacant : proc.decl.locals.all (·.byteSource.isNone)
  types : a.inputs.map Variable.ty = inputs.map (fun d => CType.fixed d.rep)
  domains : ∀ d ∈ inputs, Workers.ValidDomain d
  published : proc.decl.liveOnExit true result
  checks : a.checks = preflight inputs

private def expect (reason : String) {claim : Prop} [Decidable claim] : Result (PLift claim) :=
  if h : claim then .ok ⟨h⟩ else .error reason

def valueInputs (q : Proc) : Result (PLift (¬q.args.any Slot.hostEdit)) :=
  expect "edited input cannot be passed as a scalar value"

private def checkSignature (proc : CheckedProc) (a : Adapter) (inputs : List IntDomain) (result : Slot) :
    Result (PLift (Signature proc a inputs result)) := do
  return ⟨{
    declared := (← expect "expected integer inputs followed by a result").down
    scalars := (← valueInputs proc.decl).down
    occupancy := (← expect "expected each input live and the result and locals vacant").down
    vacant := (← expect "expected locals without byte initializers").down
    types := (← expect "wrapper input carriers differ from the declared types").down
    domains := (← expect "unrepresentable input domain").down
    published := (← expect "the output must be live on success").down
    checks := (← expect "wrapper preflight differs from the declared input domains").down
  }⟩

structure Wrapper (unit : C.Export) where
  text : String
  last : unit.unit.definitions.getLast? = some text
  adapter : Adapter
  parsed : Parser.parseAdapter text = some adapter
  named : adapter.name = unit.symbol

def wrapper (unit : C.Export) : Result (Wrapper unit) := do
  match last : unit.unit.definitions.getLast? with
  | none => throw "missing public C definition"
  | some text =>
    match parsed : Parser.parseAdapter text with
    | none => throw "unsupported public scalar C definition"
    | some a =>
      if h : a.name = unit.symbol then return ⟨text,last,a,parsed,h⟩
      throw "wrapper name differs from the exported symbol"

structure PublicImage (graph : Checked) (root : String) (unit : C.Export) (family : BodyFamily := Bodies) extends Wrapper unit where
  image : Image graph root adapter.target unit.unit (family graph root adapter.target unit.unit)
  layout : Workers.Signature image.proc image.definition.worker
  called : adapter.Calls image.definition.worker
  inputs : List IntDomain
  result : Slot
  destination : image.proc.decl.args[inputs.length]? = some result
  shape : Signature image.proc adapter inputs result

def Wrapper.attachWith {family : BodyFamily} (w : Wrapper unit)
    (image : Image graph name w.adapter.target unit.unit (family graph name w.adapter.target unit.unit))
    (layout : Workers.Signature image.proc image.definition.worker) : Result (PublicImage graph name unit family) := do
  let inputs := image.proc.decl.args.filterMap fun s => if s.live then s.ty.intDomain? else none
  match dst : image.proc.decl.args[inputs.length]? with
  | none => throw "missing scalar output slot"
  | some result =>
    let shape ← checkSignature image.proc w.adapter inputs result
    return {
      toWrapper := w
      image, layout, inputs, result
      called := (← expect "wrapper invocation differs from the worker signature").down
      destination := dst
      shape := shape.down
    }

def Wrapper.attachUnit (w : Wrapper unit) (image : UnitImage graph name w.adapter.target unit.unit) :
    Result (PublicImage graph name unit) :=
  w.attachWith image image.certificate.signature

def Wrapper.attach (w : Wrapper unit) (image : Image graph name w.adapter.target unit.unit) :
    Result (PublicImage graph name unit) :=
  w.attachUnit (.isolated image)

def inspectExport (graph : Checked) (root : String) (unit : C.Export) : Result (PublicImage graph root unit) := do
  let w ← wrapper unit
  match inspectUnit graph root w.adapter.target unit.unit with
  | .ok direct => w.attach direct
  | .error why =>
    unless (graph.findProc? root).any Workers.hasCalls do throw why
    let t ← (Typing.certify graph root).mapError (·.reason)
    w.attachUnit (.linked (← Group.inspectUnit graph root w.adapter.target unit.unit t.val) t.property)

end Vive.Core.Native.ScalarC
