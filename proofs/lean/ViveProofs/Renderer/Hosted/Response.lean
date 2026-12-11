-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Leaving
import ViveProofs.Renderer.Hosted.Dispatch
import ViveProofs.Renderer.Groups.States

/-! A provider response determines both the Reference successor and
    the resumed C caller. The request identifies the same external
    symbol, ordered inputs and next host state in both machines. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Reply Host)
open ScalarC.Hosted
open Renderer.Groups (Active Stack Related)
variable {registry : Catalog} {p : Checked} {u : Vive.C.TranslationUnit} {root symbol : String} {n : Typing.Notes}
variable {ds : Option (List String)} {img : Image registry p root symbol u n ds} {b : Bridge registry p u.definitions}
variable {service : Host σ} {st final : σ} {s : Slots} {store : Store} {r : Reply} {policy : RunPolicy} {m : Memory}
variable {parents : List Machine.Continuation}

abbrev Asked (b : Bridge registry p texts) (h : Host σ) (s : Slots) :=
  h b.handler.symbol (arguments b.profile (gatherArgs s b.args))

def accept (b : Bridge registry p texts) (s : Slots) (reply : Reply) : Frame :=
  ⟨b.caller.proc,b.edge reply.ok,restored b s reply⟩

abbrev At (b : Bridge registry p texts) := b.caller.proc.code[b.pc]? = some b.instruction

theorem accepted (site : At b) (asked : Asked b service s st r final) :
    Provider.Step p policy (oracle registry service) ⟨b.caller.proc,b.pc,s⟩ parents m st
      (.next (accept b s r) parents m) final :=
  (adapter_step_iff b.callee site).mpr ⟨r,asked,rfl⟩

theorem answer (site : At b)
    (src : Provider.Step p policy (oracle registry service) ⟨b.caller.proc,b.pc,s⟩ parents m st next final) :
    ∃ r, Asked b service s st r final ∧ next = .next (accept b s r) parents m :=
  (adapter_step_iff b.callee site).mp src

private theorem retained (valid : b.Enter n) : img.retains.supply b.proc.decl (gatherArgs s b.args) r.ok (producedSlots b s r) := by
  have named : b.proc.decl.name = b.name := by
    have found : p.procs.find? (·.decl.name == b.name) = some b.proc := by simpa using b.callee.selected
    simpa using List.find?_some found
  unfold producedSlots Bridge.profile
  rw [produced]
  exact img.retains.staged (named.symm ▸ b.callee.selected) (by simp [b.callee.external])
    (by simpa using valid.2.1)

/-- All promised staged slots are initialized by the response. The
    adapter has a defined execution, and the paired caller resumes. -/
theorem response (valid : b.Valid ds n) (site : At b) (writes : Writes b.profile r)
    (active : Active img policy b.caller init b.pc s store) (stack : Stack img policy b.caller init parents saved_) :
    Related img policy m (.next (accept b s r) parents m) ((query b s store saved_).resume r) := by
  have parent := active.objects.at_call site
  have ready := matches_inputs valid.2.2.1 parent active.source.supplied
  obtain ⟨finish,out⟩ := publication b.callee.shape ready writes
  have edge := exit valid r.ok
  simp only [query,finish,Vive.C.Scalar.Foreign.commit,edge.1]
  apply Related.next _ stack
  refine ⟨active.member,edge.2.1,ready_after valid active.source site out,
    Groups.Cells.start (preserved valid.2.2.1 parent active.source.supplied out),?_⟩
  have src : p.procs.find? (·.decl.name == b.name) = some b.proc := by simpa using b.callee.selected
  exact .native active.history site (prepare_empty ..) src b.callee.external (retained valid.2.2.1)

end ViveProofs.Renderer.Hosted
