-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Target
import Vive.C.Scalar.Peeling.Unit

/-! Verify both optimization profiles of one emitted C product.
    The ordinary group is compared with the selected source. Then
    both sets of actual C definitions are related by the short-trip
    validator, covering the chosen path under either macro setting. -/
namespace Vive.Compiler.Rendered.Peeling
open Core
open C.Scalar.Preprocessor (specialize)
open C.Scalar.Peeling (Units Pair compare)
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
    let checks ← C.Scalar.Peeling.compare hot.definitions cold.unit.definitions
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

structure Second {source : Checked} {root : String} {action : Result C.Export} {family : BodyFamily}
    (cold : Artifact source root (Target.output false action) family) where
  hot : C.Export
  produced : Target.output true action = .ok hot
  same : hot.unit.definitions.getLast? = some cold.call.text
  body : Worker.Definition hot.unit.definitions cold.call.adapter.target
  found : Worker.resolve hot.unit.definitions cold.call.adapter.target = some body.worker
  pair : Pair body.worker cold.call.image.definition.worker
  units : Units hot.unit.definitions cold.product.unit.definitions

def second (cold : Artifact source root (Target.output false action) family) : Result (Second cold) :=
  match made : Target.output true action with
  | .error why => .error why
  | .ok hot => do
    if h : hot.unit.definitions.getLast? = some cold.call.text then
      match found : Worker.locate cold.call.adapter.target hot.unit.definitions with
      | none => throw "missing hot worker"
      | some body =>
        let checked ← C.Scalar.Peeling.validate body.worker cold.call.image.definition.worker
        let units ← C.Scalar.Peeling.compare hot.unit.definitions cold.product.unit.definitions
        return ⟨hot,made,h,body,by rw [Worker.resolve,found];rfl,checked,units.down⟩
    else throw "different public adapters between target profiles"

structure Public (p : Checked) (root : String) (action : Result C.Export) where
  cold : Artifact p root (Target.output false action)
  other : Second cold

structure PublicHosted (p : Checked) (root : String) (action : Result C.Export) where
  cold : Hosted.Artifact p root (Target.output false action)
  other : Second cold.toArtifact

def readArtifact (source : Checked) (root : String) (action : Result C.Export)
    (optimized : Thunk (Result Checked)) (types := Typing.certify source root) : Result (Public source root action) := do
  let cold ← Rendered.readArtifact source root (Target.output false action) optimized types
  return ⟨cold,← second cold⟩

def publicCall (input source : Checked) (root : String) (req : Request) :
    Result (Public source root (req.emit input root)) :=
  readArtifact source root (req.emit input root) (Thunk.mk fun _ => do return (← req.prepare source root).lowering.graph)

def hostedCall (input source : Checked) (root : String) (req : Request) :
    Result (PublicHosted source root (req.emit input root)) := do
  let cold ← Target.hostedCall false input source root req
  return ⟨cold,← second cold.toArtifact⟩

end Vive.Compiler.Rendered.Peeling
