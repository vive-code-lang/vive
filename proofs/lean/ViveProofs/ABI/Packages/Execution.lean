-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Packages.Native
import ViveProofs.ABI.Tuple.Canonical

/-!
# Calling a package member from C

Take a public member and its externally linked or header-inline C
definition. Match its actual worker to the selected Reference graph
of that member. A second candidate graph may account for optimization,
provided the comparison validates every public observation.
-/
namespace ViveProofs.ABI.Packages
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler.ValueABI (entryArgs Words)
open Vive.Compiler.ValueABI.Rendered (Origin Body inspectBody)
open Renderer.Optimization (Completed)

variable {c : Host types m n request recipe}

structure Call (p : Emitted c header) (input : Checked) where
  source : Checked
  selected : ∃ names, input.prepareRoots request.name = .ok (source,names)
  target : Checked
  body : Body p.image.adapter c.schema.shape.width p.output.width target request.name p.unit
  origin : Origin source target request.name c.schema.shape.width p.output.width

/-- The unit and called name come from the requested package emission.
Reconstruction and lowering supply a candidate for the comparison. -/
def Emitted.attach (p : Emitted c header) (input : Checked) : Result (Call p input) := do
  let name := request.name
  let ⟨(source,names),selected⟩ ← Result.attach (input.prepareRoots name)
  let args := c.schema.shape.width
  let slots := p.output.width
  if let .ok body := inspectBody p.image.adapter args slots source name p.unit then
    return ⟨source,⟨names,selected⟩,source,body,body.origin⟩
  let req : Vive.Compiler.Rendered.Request := {symbol := request.symbol}
  let l ← req.lower source name (← source.procedure name)
  let target ← (Typing.reconstruct l.graph name (CallFrame.infer l.graph)).mapError (·.reason)
  let typed := .ok ⟨target.notes,target.checked.typed⟩
  let body ← inspectBody p.image.adapter args slots target.graph name p.unit typed
  let origin ← (Vive.Compiler.ValueABI.Rendered.compare source target.graph name args slots).mapError (·.reason)
  return ⟨source,⟨names,selected⟩,target.graph,body,origin⟩

namespace Call
variable {p : Emitted c header} (cert : Call p input)

def run (w : Words) (dst : Destinations) (caller : Store) (fuel : Nat) : TupleResult :=
  runTuple p.code.code cert.body.image.definition.text (Tuple.args w c.schema.shape.width) dst caller fuel p.unit.definitions

theorem definitions :
    p.code.code ∈ p.unit.definitions ∧ cert.body.image.definition.text ∈ p.unit.definitions ∧
      Parser.Tuple.parse p.code.code = some p.image.adapter ∧
      Parser.parseWorker cert.body.image.definition.text = some cert.body.image.definition.worker ∧
      p.image.adapter.target = cert.body.image.definition.worker.name :=
  ⟨p.definition.1, cert.body.image.definition.member, p.definition.2,
    cert.body.image.definition.parsed,cert.body.called.1⟩

theorem malformed (invalid : ¬c.schema.shape.legal w 0 ∨ ¬Tuple.DestinationsOK p.image.adapter dst) :
    cert.run w dst caller fuel = .returned false none caller := by
  simp only [run,runTuple,p.image.parsed,cert.body.image.definition.parsed]
  exact p.rejected cert.body.called invalid

def arguments (p : Emitted c header) (w : Words) :=
  entryArgs c.schema.shape.width (c.schema.shape.width + p.output.width) w

variable {w : Words} (ok : c.schema.shape.legal w 0) (ranges : Tuple.DestinationsOK p.image.adapter dst)
  (objects : Tuple.Objects p.image.adapter dst caller)
include ok ranges objects

theorem behavior (fuel : Nat) :
    Tuple.Behavior false dst caller c.schema.shape.width p.output.width mem
      (exec cert.target policy fuel (frame cert.body.image.proc (arguments p w)) [] mem)
      (cert.run w dst caller fuel) := by
  apply Tuple.behavior p.image cert.body _ objects ranges fuel
  rw [p.admission,(c.schema.shape.plan_iff c.schema.parameters.valid).mpr ok]

/-- A completed call to the selected member has the same status and
the same published words in the generated C translation unit. -/
theorem source_to_c (done : Completed cert.source cert.origin.proc policy (arguments p w) mem result final) :
    final = mem ∧ ∃ fuel, Tuple.Receipt false dst caller c.schema.shape.width p.output.width
      (cert.run w dst caller fuel) result :=
  Tuple.reference_receipt cert.origin cert.body (cert.behavior ok ranges objects) done

/-- Every completed call to the public C entry is possible in the
original graph under the same incoming values. -/
theorem c_to_source (ran : cert.run w dst caller fuel = .returned success fields store) :
    ∃ result, Completed cert.source cert.origin.proc policy (arguments p w) mem result mem ∧
      Tuple.Receipt false dst caller c.schema.shape.width p.output.width (.returned success fields store) result :=
  Tuple.receipt_reference cert.origin cert.body (cert.behavior ok ranges objects fuel) ran

end Call
namespace Call
open Vive.Compiler.ValueABI.Results (OnSuccess conditional)
variable {p : Emitted c header} (cert : Call p input)

def results (hints : Vive.Compiler.ValueABI.Results.Hints := fun _ => .error "missing retained declaration") :=
  let helpers := Vive.Compiler.ValueABI.Results.contracts cert.source request.name hints
  conditional cert.source cert.origin.proc c.schema.shape p.output c.schema.parameters.valid p.result.valid
    cert.origin.physical helpers

theorem canonical (proof : ∀ w, c.schema.shape.legal w 0 →
    OnSuccess cert.source cert.origin.proc c.schema.shape.width p.output w)
    (objects : Tuple.Objects p.image.adapter dst caller)
    (ran : cert.run w dst caller fuel = .returned true fields store) :
    Tuple.Canonical p.output false dst caller (.returned true fields store) := by
  by_cases valid : c.schema.shape.legal w 0 ∧ Tuple.DestinationsOK p.image.adapter dst
  · obtain ⟨_,done,receipt⟩ := cert.c_to_source (policy := {}) (mem := {}) valid.1 valid.2 objects ran
    exact Tuple.canonical_receipt (proof _ valid.1) cert.origin.physical.1 done receipt
  · rw [cert.malformed (Classical.not_and_iff_not_or_not.mp valid)] at ran
    cases ran

end Call
end ViveProofs.ABI.Packages
