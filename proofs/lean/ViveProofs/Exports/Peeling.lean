-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Profiles
import ViveProofs.Renderer.Peeling.Source
import ViveProofs.Renderer.Peeling.Wrapped

/-!
# The public output of a peeled loop

A single certificate covers either outcome of the compiler's speed
condition. Its ordinary body agrees with the source, and the selected
C body has the same terminating outputs under any macro environment.
-/
namespace ViveProofs.Exports.Peeling
open Vive.Core Reference
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.Compiler.Rendered.Peeling (Public PublicHosted)
open Vive.C.Scalar.Foreign (Service responses)
open Native.ScalarC.Hosted (Supplies catalog)

abbrev Closed (s : Surface.Selected input src registry root) (r : Request) := Public s.graph root (r.emit input root)
abbrev Open (s : Surface.Selected input src registry root) (r : Request) := PublicHosted s.graph root (r.emit input root)

def certify (s : Surface.Selected input src registry root) (r : Request) : Result (Closed s r) :=
  Vive.Compiler.Rendered.Peeling.publicCall input s.graph root r

def certifyHosted (s : Surface.Selected input src registry root) (r : Request) : Result (Open s r) :=
  Vive.Compiler.Rendered.Peeling.hostedCall input s.graph root r

abbrev call (c : Public p root action) := Profiles.call c

theorem returns (c : Public p root action) (macros : Macros) :
    (∃ n, call c macros xs dst caller n = .returned ok out) ↔
      ∃ n, Artifact.run c.cold xs dst caller n = .returned ok out :=
  Profiles.returns c macros (fun u p => Renderer.Peeling.fits u p)

theorem served (c : PublicHosted p root action) (macros : Macros) (service : Service σ) :
    (∃ n, Target.serviceCall macros action service xs dst caller n start = (.returned ok out,final)) ↔
      ∃ n, Hosted.run c.cold service xs dst caller n start = (.returned ok out,final) :=
  Profiles.served c macros service (fun u p => Renderer.Peeling.fits u p)

variable {s : Surface.Selected input src registry root} {r : Request}

theorem source_iff (c : Closed s r) (bound : Carriers c.cold.call.inputs xs)
    (good : valid c.cold.call.inputs xs) (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros) :
    (∃ n out, call c macros xs dst caller n = .returned ok out ∧ hostResult dst ok out = bits) ↔
      Answer s.whole.meaning root policy (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits :=
  Profiles.source_iff c bound good dstReady macros (fun u p => Renderer.Peeling.fits u p)

theorem hosted_iff (c : Open s r) (host : Supplies (catalog s.graph) (responses service))
    (bound : Carriers c.cold.call.inputs xs) (good : valid c.cold.call.inputs xs)
    (dstReady : Writable c.cold.call.adapter.result dst caller) (macros : Macros) :
    (∃ n out, Target.serviceCall macros (r.emit input root) service xs dst caller n start = (.returned ok out,final) ∧
      hostResult dst ok out = bits) ↔
      AnswerWith (Hosted.serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments c.cold.call.inputs xs) m c.cold.call.inputs.length ok bits :=
  Profiles.hosted_iff c host bound good dstReady macros (fun u p => Renderer.Peeling.fits u p)

end ViveProofs.Exports.Peeling
