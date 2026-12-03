-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Services.Profiles
import ViveProofs.Renderer.Motion.Combined.Safety

/-! Defined behavior under a provider that supplies every promised
    stage. Invalid output ranges refuse before a service request. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service responses)
open Vive.C.Scalar.Scoped (frame)
open Vive.Compiler.ValueABI (Words)
open Vive.Compiler.ValueABI.Rendered.Services (Call Profiled)
open Vive.Core.Native.ScalarC.Hosted (Supplies catalog)
variable {svc : Service σ} {w : Words} {c : Call src tgt root n k style action}

theorem denied (p : Paired c u) (bad : ¬ DestinationsOK (adapter c) dst) :
    Public u svc (args w n) dst caller fuel st = (declined style k caller,st) := by
  obtain ⟨h,hit,_⟩ := Renderer.Profiles.resolve p.units (found c)
  have calls := Profiles.valid p.units hit (found c) c.called
  rw [Renderer.Control.resolved] at hit
  obtain ⟨physical,read,rfl⟩ := Option.map_eq_some'.mp hit
  have match_ : (adapter c).Calls physical := by simpa [TupleAdapter.Calls] using calls
  have no := mt (range_decision _ c.public_.shape.ranges).mp bad
  have args_ : admitted ((adapter c).lookup (args w n)) (adapter c).checks = some true := by
    rw [adapter,c.public_.shape.checks]; rfl
  simp only [Public,Shared.External.Tuple.call,p.end_,Option.bind,c.public_.parsed,read,Shared.External.Tuple.invoke,
    TupleAdapter.start,if_pos match_,args_,if_neg no]
  exact congrArg (fun x => (x,st)) (Shape.refused c.public_.shape)

theorem safe (p : Paired c u) (host : Supplies (catalog src) (responses svc)) (objects : Objects (adapter c) dst caller) :
    (Public u svc (args w n) dst caller fuel st).1 ≠ .undefined := by
  by_cases good : DestinationsOK (adapter c) dst
  · obtain ⟨h,hit,_⟩ := Renderer.Profiles.resolve p.units (found c)
    have match_ := Profiles.valid p.units hit (found c) c.called
    obtain ⟨⟨state,last⟩,sent,prog⟩ := invocation (w := h) (svc := svc) (caller := caller) (st := st)
      p.end_ c.public_.parsed hit match_ (allowed (w := w) c good) fuel
    rw [sent]
    cases state with
    | running => intro no; cases no
    | undefined =>
      have steps := Renderer.Hosted.replay_prefix prog
      have prev := Renderer.Motion.Combined.failed p.units hit (found c) (live w c) steps
      exact (Renderer.Hosted.defined c.certified (initial c w) host prev rfl).elim
    | returned flag work =>
      have done := Renderer.Hosted.run_of_replay prog
      have cold := (logical p hit).mpr ⟨work,rfl,done⟩
      obtain ⟨_,_,pub_⟩ := Renderer.Hosted.c_to_source c.certified (inputs c w) (initial c w) host cold {} {}
      obtain ⟨_,_,_,done⟩ := Profiles.observed (published c objects good pub_)
      change (adapter c).finish dst caller (.returned flag work) ≠ .undefined
      rw [←field (c := c) (h := h) flag,done]
      simp
  · rw [denied p good]; intro h; cases h

theorem invalid_destination (c : Call src tgt root n k style action) (bad : ¬ DestinationsOK (adapter c) dst) :
    run c svc w dst caller st fuel = (declined style k caller,st) := denied .refl bad

theorem defined (c : Call src tgt root n k style action) (host : Supplies (catalog src) (responses svc))
    (objects : Objects (adapter c) dst caller) : (run c svc w dst caller st fuel).1 ≠ .undefined := safe .refl host objects

variable (p : Profiled src tgt root n k style action) (macros : Preprocessor.Macros)

theorem invalid_profile (bad : ¬ DestinationsOK (adapter p.cold) dst) :
    selected action macros svc (args w n) dst caller st fuel = (declined style k caller,st) := by
  obtain ⟨product,hit,h⟩ := active p macros
  rw [selected,hit]
  exact denied h bad

theorem profile_defined (host : Supplies (catalog src) (responses svc)) (objects : Objects (adapter p.cold) dst caller) :
    (selected action macros svc (args w n) dst caller st fuel).1 ≠ .undefined := by
  obtain ⟨product,hit,h⟩ := active p macros
  rw [selected,hit]
  exact safe h host objects

end ViveProofs.ABI.Tuple.Services
