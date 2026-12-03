-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Profiles
import ViveProofs.Renderer.Motion.Source
import ViveProofs.Renderer.Motion.Combined.Wrapped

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

abbrev call (c : Public p root action) := Profiles.call c

theorem returns (c : Public p root action) (macros : Macros)
    (bound : Carriers c.cold.call.inputs xs) :
    (∃ n, call c macros xs dst caller n = .returned ok out) ↔
      ∃ n, Artifact.run c.cold xs dst caller n = .returned ok out :=
  Profiles.returns c macros (fun u p => Renderer.Motion.Combined.fits u p (carried c.cold.call bound))

theorem served (c : PublicHosted p root action) (macros : Macros) (service : Service σ)
    (bound : Carriers c.cold.call.inputs xs) :
    (∃ n, Target.serviceCall macros action service xs dst caller n start = (.returned ok out,final)) ↔
      ∃ n, Hosted.run c.cold service xs dst caller n start = (.returned ok out,final) :=
  Profiles.served c macros service (fun u p => Renderer.Motion.Combined.fits u p (carried c.cold.call bound))

variable {s : Surface.Selected input src registry root} {r : Request}

theorem source_iff (c : Closed s r) (bound : Carriers c.cold.call.inputs xs)
    (good : valid c.cold.call.inputs xs) (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros) :
    (∃ n out, call c macros xs dst caller n = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer s.whole.meaning root policy (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits :=
  Profiles.source_iff c bound good dstReady macros (fun u p => Renderer.Motion.Combined.fits u p (carried c.cold.call bound))

theorem hosted_iff (c : Open s r) (host : Supplies (catalog s.graph) (responses service))
    (bound : Carriers c.cold.call.inputs xs) (good : valid c.cold.call.inputs xs)
    (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros) :
    (∃ n out, Target.serviceCall macros (r.emit input root) service xs dst caller n start = (.returned ok out,final) ∧
      hostResult dst ok out = bits) ↔
      AnswerWith (Hosted.serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits :=
  Profiles.hosted_iff c host bound good dstReady macros (fun u p => Renderer.Motion.Combined.fits u p (carried c.cold.call bound))

end ViveProofs.Exports.Motion
