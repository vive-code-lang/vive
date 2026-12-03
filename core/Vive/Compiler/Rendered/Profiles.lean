-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Target
import Vive.C.Scalar.Profiles.Unit

/-! Verify both optimization profiles of one emitted C product.
    The ordinary group is compared with the selected source. Then
    one validator relates the two sets of actual C definitions. -/
namespace Vive.Compiler.Rendered.Profiles
open Core
open C.Scalar.Preprocessor (specialize)
open C.Scalar.Profiles (Units Family)
open Native.ScalarC (BodyFamily Bodies)

structure Selected (strategy : Family) (emission : Result C.TranslationUnit) (witness : C.TranslationUnit → Type)
    extends Target.Selected false emission witness where
  hot : C.TranslationUnit
  active : specialize true original = some hot
  paired : Units (strategy hot.definitions) hot.definitions unit.definitions

def pair (strategy : Family) (cold : Target.Selected false emission proof) : Result (Selected strategy emission proof) := do
  match active : specialize true cold.original with
  | none => throw "unsupported conditional C directives"
  | some hot =>
    let checks ← C.Scalar.Profiles.compare (strategy hot.definitions) hot.definitions cold.unit.definitions cold.original.definitions
    return ⟨cold,hot,active,checks.down⟩

abbrev Closed (strategy : Family) (p : Checked) (l : Native.Lowering) (root : String) :=
  Selected strategy l.render (Groups.Chain p l.graph root (l.toModule.symbol root))

abbrev Open (strategy : Family) (p : Checked) (l : Native.Lowering) (root : String) :=
  Selected strategy l.render (fun u => Hosted.Certified p l.graph root (l.toModule.symbol root) u)

def group (strategy : Family) (p : Checked) (l : Native.Lowering) (root : String) (raw := Emitted.read l) : Result (Closed strategy p l root) := do
  pair strategy (← Target.group false p l root raw)

def hosted (strategy : Family) (p : Checked) (l : Native.Lowering) (root : String) (raw := Emitted.read l) : Result (Open strategy p l root) := do
  pair strategy (← Target.hosted false p l root raw)

open C.Scalar (Worker)

structure Partner (strategy : Family) (action : Result C.Export) (product : C.Export)
    (wrapper symbol : String) (worker : Worker) where
  hot : C.Export
  produced : Target.output true action = .ok hot
  same : hot.unit.definitions.getLast? = some wrapper
  body : Worker.Definition hot.unit.definitions symbol
  found : Worker.resolve hot.unit.definitions symbol = some body.worker
  pair : (strategy hot.unit.definitions).Pair body.worker worker
  units : Units (strategy hot.unit.definitions) hot.unit.definitions product.unit.definitions

def partner (strategy : Family) (action : Result C.Export) (product : C.Export)
    (wrapper symbol : String) (worker : Worker) : Result (Partner strategy action product wrapper symbol worker) :=
  match made : Target.output true action with
  | .error why => .error why
  | .ok hot => do
    if h : hot.unit.definitions.getLast? = some wrapper then
      match found : Worker.locate symbol hot.unit.definitions with
      | none => throw "missing hot worker"
      | some body =>
        let raw := action.toOption.elim [] (·.unit.definitions)
        let checks := strategy hot.unit.definitions
        let checked ← checks.validate body.worker worker raw
        let units ← C.Scalar.Profiles.compare checks hot.unit.definitions product.unit.definitions raw
        return ⟨hot,made,h,body,by rw [Worker.resolve,found];rfl,checked,units.down⟩
    else throw "different public adapters between target profiles"

abbrev Second (strategy : Family) {source : Checked} {root : String} {action : Result C.Export} {family : BodyFamily}
    {policy : Optimization.Assumptions} (cold : Artifact source root (Target.output false action) family policy) :=
  Partner strategy action cold.product cold.call.text cold.call.adapter.target cold.call.image.definition.worker

def second (strategy : Family) (cold : Artifact source root (Target.output false action) family policy) : Result (Second strategy cold) :=
  partner strategy action cold.product cold.call.text cold.call.adapter.target cold.call.image.definition.worker

structure Public (strategy : Family) (p : Checked) (root : String) (action : Result C.Export) where
  cold : Artifact p root (Target.output false action)
  other : Second strategy cold

structure PublicHosted (strategy : Family) (p : Checked) (root : String) (action : Result C.Export) where
  cold : Hosted.Artifact p root (Target.output false action)
  other : Second strategy cold.toArtifact

def readArtifact (strategy : Family) (source : Checked) (root : String) (action : Result C.Export)
    (optimized : Thunk (Result Checked)) (types := Typing.certify source root)
    (choices : Thunk (List Optimization.Worker) := Thunk.pure []) : Result (Public strategy source root action) := do
  let cold ← Rendered.readArtifact source root (Target.output false action) optimized types choices
  return ⟨cold,← second strategy cold⟩

def publicCall (strategy : Family) (input source : Checked) (root : String) (req : Request) :
    Result (Public strategy source root (req.emit input root)) :=
  let plan := req.candidate source root
  readArtifact strategy source root (req.emit input root) plan.graph (choices := plan.choices)

def hostedCall (strategy : Family) (input source : Checked) (root : String) (req : Request) :
    Result (PublicHosted strategy source root (req.emit input root)) := do
  let cold ← Target.hostedCall false input source root req
  return ⟨cold,← second strategy cold.toArtifact⟩

end Vive.Compiler.Rendered.Profiles
