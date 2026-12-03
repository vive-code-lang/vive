-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Observation
import Vive.Compiler.RenderedFloating

/-!
# End-to-end returns of a mixed worker with ambient calls

For a compatible ordinary arithmetic platform and an arbitrary
ambient host, the two workers have exactly the same possible
completed observations. These include each live result slot,
the status and the final host state. Source executions preserve
the Core heap. The initial C worker is the definition resolved
by its actual symbol in the rendered unit. If the ordinary
workers use only raw bit transport, their behavior is independent
of the ordinary arithmetic platform.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Native.FloatingC.Hosted (Image)
open Vive.C.Floating (Platform)

variable {p : Checked} {u : Vive.C.TranslationUnit} (img : Image p name sym u)

abbrev Inputs := Flow.Arguments img.root.view

def SourceResult (policy : RunPolicy) (host : Environment p σ) (args : Slots)
    (m : Memory) (start : σ) (ok : Bool) (values : Slots) (stop : σ) :=
  ∃ s, Execution p policy host (Machine.frame img.proc args) [] m start (.returned ok s) m stop ∧
    visible img.proc.decl s = values

def begin (args : Slots) : Vive.C.Floating.Program.State :=
  .running img.worker ⟨img.worker.entry, Renderer.Floating.initial img.worker args⟩ []

def TargetResult (platform : Platform) (host : Environment p σ) (args : Slots)
    (start : σ) (ok : Bool) (values : Slots) (stop : σ) :=
  ∃ n store, Trace u platform host n (begin img args) start (.returned ok store) stop ∧
    observed img.proc.decl ok store = values

variable {host : Environment p σ}

theorem worker_iff (args : Inputs img xs) (model : Compatible img platform) :
    TargetResult img platform host xs start ok values stop ↔ SourceResult img policy host xs m start ok values stop := by
  constructor
  · rintro ⟨_,_,trace,rfl⟩
    obtain ⟨_,exec,done⟩ := reverse trace (Group.begin args) model policy m
    exact ⟨_,exec,(observation done).symm⟩
  · rintro ⟨_,exec,rfl⟩
    obtain ⟨n,_,_,store,eq,_,run,done⟩ := forward exec (Group.begin args) model
    cases eq
    exact ⟨n,store,run,observation done⟩

theorem bit_worker (args : Inputs img xs) (raw : img.primitives = []) :
    TargetResult img platform host xs start ok values stop ↔ SourceResult img policy host xs m start ok values stop :=
  worker_iff img args (Group.Compatible.raw raw)

theorem canonical_worker (args : Inputs img xs) :
    TargetResult img canonical host xs start ok values stop ↔ SourceResult img policy host xs m start ok values stop :=
  worker_iff img args Group.Compatible.reference

theorem bounded (args : Inputs img xs) (fwd : img.Forward) (model : Compatible img platform)
    (trace : Trace u platform host n (begin img xs) start target stop) : n ≤ img.budget :=
  length_le trace (Group.begin args) model fwd {} {}

end ViveProofs.Renderer.Floating.Hosted
