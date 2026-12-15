-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Services

/-!
# Local public calls

On a provider-free graph the service oracle admits no calls. A
completed invocation then reduces to an ordinary Reference run.
The same public contract applies when refusal leaves initialized
values in the worker's private output cells.
-/
namespace ViveProofs.ABI.Tuple.Services
open Vive.Core Reference Native.ScalarC.Hosted
open Vive.Compiler.Correspondence.Link (outcome)
open Vive.Compiler.Optimization (providerFree)
open Vive.Compiler.ValueABI (Words entryArgs)
open Vive.Compiler.ValueABI.Rendered.Services (Call Profiled)
open Vive.C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
variable {svc : Service σ}

private theorem absent (h : providerFree graph) : catalog graph name = none := by
  unfold catalog Native.External.catalog
  rw [List.filterMap_eq_nil_iff.mpr ?_]
  · rfl
  intro q mem
  have none_ := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h q mem)
  simp only [none_]

theorem any_service (h : providerFree graph) : Supplies (catalog graph) svc_ := by
  intro name _ _ _ _ _ hit
  rw [absent h] at hit
  cases hit

theorem service_closed (h : providerFree graph) : Exports.Hosted.serviceOracle graph svc = Provider.closed := by
  funext leaf args m st out final
  cases leaf <;> simp [Exports.Hosted.serviceOracle,oracle,Provider.closed,absent h]

def Local (s : Surface.Selected input text registry root) (n k : Nat) (policy : RunPolicy)
    (w : Words) (m : Memory) (st : σ) (obs : Observation) (out : Memory) (last : σ) :=
  last = st ∧ ∃ proc fuel result, s.whole.meaning.findProc? root = some proc ∧
    Machine.exec s.whole.meaning policy fuel (Machine.frame proc (entryArgs n (n+k) w)) [] m = .ok (result,out) ∧
    project (n+k) (outcome result) = obs

variable (s : Surface.Selected input text registry root) (h : providerFree s.graph)
include h

theorem ordinary : Retained s n k policy svc w m st = Local s n k policy w m st := by
  funext obs out last
  unfold Retained Exports.Hosted.Observed Exports.Hosted.ObservedWith Local
  rw [service_closed h]
  apply propext
  constructor
  · rintro ⟨_,⟨q,stop,found,done,rfl⟩,rec⟩
    obtain ⟨eq,n,run_⟩ := done.closed
    exact ⟨eq,q,n,stop,found,run_,rec⟩
  · rintro ⟨rfl,q,_,stop,found,ran,rec⟩
    exact ⟨_,⟨q,stop,found,.of_exec ran,rfl⟩,rec⟩

theorem local_call (c : Call s.graph low root n k style action)
    (objects : Objects (adapter c) dst caller) (ranges : DestinationsOK (adapter c) dst) :
    Agreement (Local s n k policy w m st) n k style m dst caller (run c svc w dst caller st) := by
  rw [←ordinary (svc := svc) s h]
  exact source s (any_service h) c objects ranges

theorem local_profile (c : Profiled s.graph low root n k style action)
    (objects : Objects (adapter c.cold) dst caller) (ranges : DestinationsOK (adapter c.cold) dst) :
    Agreement (Local s n k policy w m st) n k style m dst caller (selected action macros svc (args w n) dst caller st) := by
  rw [←ordinary (svc := svc) s h]
  exact source_profile s (any_service h) c macros objects ranges

end ViveProofs.ABI.Tuple.Services
