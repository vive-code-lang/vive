-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Hosted.Invoke
import ViveProofs.Exports.Source

/-!
# Public scalar exports with stateful external calls

The source and the C interpreter consult the same synchronous word
service. Given its promised output writes, both executions have the
same possible return status, published word and final service state.
The emitted unit supplies the public wrapper, all invoked definitions
and the external prototypes. The exporter checks the requested trusts.
-/
namespace ViveProofs.Exports.Hosted
open Vive.Core Reference Native.ScalarC.Hosted
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.Correspondence
abbrev Artifact := Vive.Compiler.Rendered.Hosted.Artifact
variable {service : Service σ} {start final : σ} {p : Checked} {root : String}
variable (c : Artifact p root action)

abbrev serviceOracle (p : Checked) (service : Service σ) := oracle (catalog p) (responses service)
abbrev Returns (c : Artifact p root action) (service : Service σ) (xs : List Int) (dst : Nat)
    (caller : Store) (start final : σ) (ok : Bool) (bits : Option UInt64) :=
  ∃ fuel out, run c service xs dst caller fuel start = (.returned ok out,final) ∧ hostResult dst ok out = bits

theorem publication (host : Supplies (catalog p) (responses service)) (bound : Carriers c.call.inputs xs)
    (good : valid c.call.inputs xs) (dstReady : Writable c.call.adapter.result dst caller)
    (got : run c service xs dst caller n start = (.returned ok store,final)) (m : Memory) (policy : RunPolicy) :
    ∃ slots, Specification.Completed c.target root policy (serviceOracle p service)
      (Exports.arguments c.call.inputs xs) m start (some (ok,slots)) m final ∧
      Publication c.call.adapter.result c.call.inputs.length dst caller slots ok store := by
  rw [accepts_input c bound good] at got
  cases next : invoke c service xs n start with
  | mk result state =>
    rw [next] at got
    obtain ⟨status,same⟩ := Prod.mk.inj got
    change state = final at same
    subst state
    cases result with
    | undefined | running => cases status
    | returned flag work =>
      obtain ⟨slots,ran,pub⟩ := from_worker c host bound next m policy
      obtain ⟨out,hit,published⟩ := finish c dstReady pub
      cases hit.symm.trans status
      exact ⟨slots,⟨_,_,c.call.image.selected,ran,rfl⟩,published⟩

private theorem target_iff (host : Supplies (catalog p) (responses service)) (bound : Carriers c.call.inputs xs)
    (good : valid c.call.inputs xs) (dstReady : Writable c.call.adapter.result dst caller) :
    Returns c service xs dst caller start final ok bits ↔
      AnswerWith (serviceOracle p service) start final c.target root policy
        (Exports.arguments c.call.inputs xs) m c.call.inputs.length ok bits := by
  constructor
  · rintro ⟨_,_,got,value⟩
    obtain ⟨slots,ran,pub⟩ := publication c host bound good dstReady got m policy
    exact ⟨slots,ran,pub.same.symm.trans value⟩
  · rintro ⟨slots,⟨q,stop,found,ran,outcome⟩,value⟩
    cases Option.some.inj (c.call.image.selected.symm.trans found)
    obtain ⟨flag,vs,work,returned,_,body,pub⟩ :=
      Renderer.Hosted.realized c.call.image.certificate.typed host ran (initial c bound)
    rw [returned] at outcome
    cases outcome
    obtain ⟨fuel,replay⟩ := Renderer.Hosted.replay_of_run body
    change invoke c service xs fuel start = _ at replay
    obtain ⟨out,hit,published⟩ := finish c dstReady pub
    refine ⟨fuel,out,?_,published.same.trans value⟩
    rw [accepts_input c bound good,replay]
    simp only [Program.State.view,hit]

theorem selected_iff (host : Supplies (catalog p) (responses service)) (bound : Carriers c.call.inputs xs)
    (good : valid c.call.inputs xs) (dstReady : Writable c.call.adapter.result dst caller) :
    Returns c service xs dst caller start final ok bits ↔
      AnswerWith (serviceOracle p service) start final p root policy
        (Exports.arguments c.call.inputs xs) m c.call.inputs.length ok bits :=
  (target_iff c host bound good dstReady).trans
    (answers_with_iff c.toArtifact bound (Renderer.Hosted.supplies_values c.covered host)).symm

abbrev Certified (s : Surface.Selected input src registry root) (req : Request) :=
  Artifact s.graph root (req.emit input root)

def certify (s : Surface.Selected input src registry root) (req : Request) : Result (Certified s req) :=
  Vive.Compiler.Rendered.Hosted.readExport input s.graph root req

variable {s : Surface.Selected input src registry root} (proof : Certified s req)

theorem authorized : proof.call.adapter.name = req.symbol ∧ Authorized s.graph req.options.trusted := by
  obtain ⟨_,trace⟩ := selected (s := s) proof.emitted
  exact ⟨proof.call.named.trans trace.symbol,trace.allowed⟩

theorem source_iff (host : Supplies (catalog s.graph) (responses service)) (bound : Carriers proof.call.inputs xs)
    (good : valid proof.call.inputs xs) (dstReady : Writable proof.call.adapter.result dst caller) :
    Returns proof service xs dst caller start final ok bits ↔
      AnswerWith (serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments proof.call.inputs xs) m proof.call.inputs.length ok bits := by
  simpa only [AnswerWith, Specification.completed_iff s.whole] using selected_iff proof host bound good dstReady

/-- Public observation on the physical graph, with every original copy
    of the loop labels and their C continuations. -/
theorem source_physical_iff (host : Supplies (catalog s.graph) (responses service)) (bound : Carriers proof.call.inputs xs)
    (good : valid proof.call.inputs xs) (dstReady : Writable proof.call.adapter.result dst caller) :
    (∃ fuel out, Renderer.Control.physicalExport proof.product service xs dst caller fuel start = (.returned ok out,final) ∧
      hostResult dst ok out = bits) ↔
      AnswerWith (serviceOracle s.graph service) start final s.whole.meaning root policy
        (Exports.arguments proof.call.inputs xs) m proof.call.inputs.length ok bits := by
  simpa only [Returns,isolated,Renderer.Control.export_iff] using source_iff proof host bound good dstReady

end ViveProofs.Exports.Hosted
