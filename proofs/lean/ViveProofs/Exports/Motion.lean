-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Target
import ViveProofs.Renderer.Motion.Source
import ViveProofs.Renderer.Motion.Wrapped

/-!
# The public output of a loop with hoisted calculations

A single certificate covers either outcome of the compiler's speed
condition. Its ordinary body agrees with the source, and the selected
C body has the same terminating outputs under any macro environment.
-/
namespace ViveProofs.Exports.Motion
open Vive.Core Reference
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.Compiler.Rendered.Motion (Public PublicHosted)
open Vive.C.Scalar.Foreign (Service responses)
open Native.ScalarC.Hosted (Supplies catalog)

abbrev Closed (s : Surface.Selected input src registry root) (r : Request) := Public s.graph root (r.emit input root)
abbrev Open (s : Surface.Selected input src registry root) (r : Request) := PublicHosted s.graph root (r.emit input root)

def certify (s : Surface.Selected input src registry root) (r : Request) : Result (Closed s r) :=
  Vive.Compiler.Rendered.Motion.publicCall input s.graph root r

def certifyHosted (s : Surface.Selected input src registry root) (r : Request) : Result (Open s r) :=
  Vive.Compiler.Rendered.Motion.hostedCall input s.graph root r

theorem carried (img : Native.ScalarC.PublicImage p name unit family) (bound : Carriers img.inputs xs) :
    Renderer.Motion.Carried img.adapter xs := by
  intro i mode
  rw [← List.getElem?_map,img.shape.types,List.getElem?_map] at mode
  obtain ⟨d,read,ty⟩ := Option.map_eq_some'.mp mode
  obtain ⟨n,got,fit⟩ := bound.range _ _ read
  have wide : CType.u64.Fits n := ty ▸ (Renderer.fits_fixed d.rep n).mpr fit
  exact ⟨intWord n,by rw [Renderer.Workers.decoded n wide]; exact got⟩

def call (c : Public p root action) (macros : Macros) (xs : List Int) (dst : Nat) (caller : Store) (n : Nat) :=
  Target.call macros action c.cold.call.text
    (if speed macros then c.other.body.text else c.cold.call.image.definition.text) xs dst caller n

theorem returns (c : Public p root action) (macros : Macros)
    (bound : Carriers c.cold.call.inputs xs) :
    (∃ n, call c macros xs dst caller n = .returned ok out) ↔
      ∃ n, Artifact.run c.cold xs dst caller n = .returned ok out := by
  cases flags : speed macros
  · simp only [call,flags,Bool.false_eq_true,↓reduceIte,Target.call,Renderer.Shared.export_eq,Target.produced flags c.cold.emitted,
      (Artifact.physical c.cold).returns]
  simp only [call,flags,↓reduceIte,Target.call,Renderer.Shared.export_eq,Target.produced flags c.other.produced,Artifact.isolated,
    ← (Renderer.Control.public_ _ _).returns]
  simp only [runExport,c.cold.call.parsed,c.other.body.parsed,c.cold.call.image.definition.parsed]
  obtain ⟨pair⟩ := Renderer.Profiles.paired c.other.units c.other.found c.cold.call.image.resolved
  exact Renderer.Profiles.wrapper (Renderer.Motion.fits c.other.units pair (carried c.cold.call bound))

theorem served (c : PublicHosted p root action) (macros : Macros) (service : Service σ)
    (bound : Carriers c.cold.call.inputs xs) :
    (∃ n, Target.serviceCall macros action service xs dst caller n start = (.returned ok out,final)) ↔
      ∃ n, Hosted.run c.cold service xs dst caller n start = (.returned ok out,final) := by
  cases flags : speed macros
  · simp only [Target.serviceCall,Target.produced flags c.cold.emitted,Hosted.isolated,Renderer.Control.export_iff]
  simp only [Target.serviceCall,Target.produced flags c.other.produced,Hosted.isolated,← Renderer.Control.export_iff]
  apply Renderer.Profiles.public_ c.other.units (c.other.same.trans c.cold.call.last.symm) _ service
  intro wrap parsed h w match_
  simp only [c.cold.call.last,Option.bind,c.cold.call.parsed] at parsed
  cases Option.some.inj parsed
  exact Renderer.Motion.fits c.other.units match_ (carried c.cold.call bound)

private theorem observable {a b : Nat → Store → Prop} (eq : ∀ out, (∃ n, a n out) ↔ ∃ n, b n out) :
    (∃ n out, a n out ∧ hostResult dst ok out = bits) ↔ ∃ n out, b n out ∧ hostResult dst ok out = bits := by
  constructor
  · rintro ⟨n,out,done,r⟩
    obtain ⟨k,other⟩ := (eq out).mp ⟨n,done⟩
    exact ⟨k,out,other,r⟩
  · rintro ⟨n,out,done,r⟩
    obtain ⟨k,other⟩ := (eq out).mpr ⟨n,done⟩
    exact ⟨k,out,other,r⟩

variable {s : Surface.Selected input src registry root} {r : Request}

theorem source_iff (c : Closed s r) (bound : Carriers c.cold.call.inputs xs)
    (good : valid c.cold.call.inputs xs) (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros) :
    (∃ n out, call c macros xs dst caller n = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer s.whole.meaning root policy (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits := by
  have runs (out : Store) := returns (xs := xs) (dst := dst) (caller := caller) (ok := ok) (out := out) c macros bound
  rw [observable runs]
  simpa only [Answer,AnswerWith,Specification.completed_iff s.whole] using Artifact.selected_iff c.cold bound good dstReady

theorem hosted_iff (c : Open s r) (host : Supplies (catalog s.graph) (responses service))
    (bound : Carriers c.cold.call.inputs xs) (good : valid c.cold.call.inputs xs)
    (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros) :
    (∃ n out, Target.serviceCall macros (r.emit input root) service xs dst caller n start = (.returned ok out,final) ∧
      hostResult dst ok out = bits) ↔
      AnswerWith (Hosted.serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits := by
  have runs (out : Store) := served (xs := xs) (dst := dst) (caller := caller) (ok := ok) (out := out)
    (start := start) (final := final) c macros service bound
  rw [observable runs]
  simpa only [Hosted.Returns,AnswerWith,Specification.completed_iff s.whole] using Hosted.selected_iff c.cold host bound good dstReady

end ViveProofs.Exports.Motion
