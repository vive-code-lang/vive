-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Groups
import Vive.Compiler.Rendered.Hosted
import Vive.Compiler.Rendered.HostedExport
import Vive.C.Scalar.Target.Unit

/-! A proof of a target-conditional definition identifies the emitted
    unit, the outcome of the speed condition, and the interpreted
    definitions. Public calls first perform ordinary export authorization. -/
namespace Vive.Compiler.Rendered.Target
open Core
open C.Scalar.Preprocessor (specialize)

structure Selected (fast : Bool) (action : Result C.TranslationUnit) (Proof : C.TranslationUnit → Type) where
  original : C.TranslationUnit
  emitted : action = .ok original
  unit : C.TranslationUnit
  picked : specialize fast original = some unit
  proof : Proof unit

def inspect (fast : Bool) (action : Result C.TranslationUnit) (check : ∀ u, Result (Proof u)) :
    Result (Selected fast action Proof) := do
  match action with
  | .error why => throw why
  | .ok original =>
    match h : specialize fast original with
    | none => throw "unsupported conditional C directives"
    | some u => return ⟨original,rfl,u,h,← check u⟩

private def issued (fast : Bool) (original : Result (Emitted l)) (check : ∀ u, Result (Proof u)) :
    Result (Selected fast l.render Proof) := do
  let raw ← original
  let c ← inspect fast (.ok raw.unit) check
  return ⟨c.original,raw.issued.trans c.emitted,c.unit,c.picked,c.proof⟩

abbrev Closed (fast : Bool) (p : Checked) (l : Native.Lowering) (root : String) :=
  Selected fast l.render (Groups.Chain p l.graph root (l.toModule.symbol root))

def group (fast : Bool) (p : Checked) (l : Native.Lowering) (root : String) (original := Emitted.read l) : Result (Closed fast p l root) :=
  issued fast original (fun u => Groups.compose p l.graph root (l.toModule.symbol root) u (choices := Optimization.choices l))

abbrev Open (fast : Bool) (p : Checked) (l : Native.Lowering) (root : String) :=
  Selected fast l.render (fun u => Hosted.Certified p l.graph root (l.toModule.symbol root) u)

def hosted (fast : Bool) (p : Checked) (l : Native.Lowering) (root : String) (original := Emitted.read l) : Result (Open fast p l root) :=
  issued fast original (fun u => Hosted.compose p l.graph root (l.toModule.symbol root) u (choices := Optimization.choices l))

def output (fast : Bool) (action : Result C.Export) : Result C.Export := do
  let product ← action
  let some unit := specialize fast product.unit | throw "unsupported conditional C directives"
  return {product with unit}

def publicCall (fast : Bool) (input source : Checked) (root : String) (req : Request) :
    Result (Artifact source root (output fast (req.emit input root))) :=
  let plan := req.candidate source root
  readArtifact source root (output fast (req.emit input root)) plan.graph (choices := plan.choices)

def hostedCall (fast : Bool) (input source : Checked) (root : String) (req : Request) :
    Result (Hosted.Artifact source root (output fast (req.emit input root))) :=
  let plan := req.candidate source root
  Hosted.readArtifact source root (output fast (req.emit input root)) plan.graph (choices := plan.choices)

end Vive.Compiler.Rendered.Target
