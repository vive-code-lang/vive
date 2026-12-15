-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Target
import Vive.C.Scalar.Motion.Unit

/-! Verify both optimization profiles of one emitted C product.
    The ordinary group is compared with the selected source. Then
    one validator relates the two sets of actual C definitions. -/
namespace Vive.Compiler.Rendered.Motion
open Core
open C.Scalar.Preprocessor (specialize)
open C.Scalar.Motion (Units)
open Native.ScalarC (BodyFamily Bodies)

structure Selected (emission : Result C.TranslationUnit) (witness : C.TranslationUnit → Type)
    extends Target.Selected false emission witness where
  hot : C.TranslationUnit
  active : specialize true original = some hot
  paired : Units hot.definitions unit.definitions

def pair (cold : Target.Selected false emission proof) : Result (Selected emission proof) := do
  match active : specialize true cold.original with
  | none => throw "unsupported conditional C directives"
  | some hot =>
    let checks ← C.Scalar.Motion.compare hot.definitions cold.unit.definitions
    return ⟨cold,hot,active,checks.down⟩

abbrev Closed (p : Checked) (l : Native.Lowering) (root : String) :=
  Selected l.render (Groups.Chain p l.graph root (l.toModule.symbol root))

abbrev Open (p : Checked) (l : Native.Lowering) (root : String) :=
  Selected l.render (fun u => Hosted.Certified p l.graph root (l.toModule.symbol root) u)

def group (p : Checked) (l : Native.Lowering) (root : String) (raw := Emitted.read l) : Result (Closed p l root) := do
  pair (← Target.group false p l root raw)

def hosted (p : Checked) (l : Native.Lowering) (root : String) (raw := Emitted.read l) : Result (Open p l root) := do
  pair (← Target.hosted false p l root raw)

open C.Scalar (Worker)

structure Partner (action : Result C.Export) (product : C.Export)
    (wrapper symbol : String) where
  hot : C.Export
  produced : Target.output true action = .ok hot
  same : hot.unit.definitions.getLast? = some wrapper
  body : Worker.Definition hot.unit.definitions symbol
  found : Worker.resolve hot.unit.definitions symbol = some body.worker
  units : Units hot.unit.definitions product.unit.definitions

def partner (action : Result C.Export) (product : C.Export)
    (wrapper symbol : String) : Result (Partner action product wrapper symbol) :=
  match made : Target.output true action with
  | .error why => .error why
  | .ok hot => do
    if h : hot.unit.definitions.getLast? = some wrapper then
      match found : Worker.locate symbol hot.unit.definitions with
      | none => throw "missing hot worker"
      | some body =>
        let units ← C.Scalar.Motion.compare hot.unit.definitions product.unit.definitions
        return ⟨hot,made,h,body,by rw [Worker.resolve,found];rfl,units.down⟩
    else throw "different public adapters between target profiles"

abbrev Second {source : Checked} {root : String} {action : Result C.Export} {family : BodyFamily}
    {policy : Optimization.Assumptions} (cold : Artifact source root (Target.output false action) family policy) :=
  Partner action cold.product cold.call.text cold.call.adapter.target

def second (cold : Artifact source root (Target.output false action) family policy) : Result (Second cold) :=
  partner action cold.product cold.call.text cold.call.adapter.target

structure Public (p : Checked) (root : String) (action : Result C.Export) where
  cold : Artifact p root (Target.output false action)
  other : Second cold

structure PublicHosted (p : Checked) (root : String) (action : Result C.Export) where
  cold : Hosted.Artifact p root (Target.output false action)
  other : Second cold.toArtifact

def readArtifact (source : Checked) (root : String) (action : Result C.Export)
    (optimized : Thunk (Result Checked)) (types := Typing.certify source root)
    (choices : Thunk (List Optimization.Worker) := Thunk.pure []) : Result (Public source root action) := do
  let cold ← Rendered.readArtifact source root (Target.output false action) optimized types choices
  return ⟨cold,← second cold⟩

def publicCall (input source : Checked) (root : String) (req : Request) :
    Result (Public source root (req.emit input root)) :=
  let plan := req.candidate source root
  readArtifact source root (req.emit input root) plan.graph (choices := plan.choices)

def hostedCall (input source : Checked) (root : String) (req : Request) :
    Result (PublicHosted source root (req.emit input root)) := do
  let cold ← Target.hostedCall false input source root req
  return ⟨cold,← second cold.toArtifact⟩

end Vive.Compiler.Rendered.Motion
