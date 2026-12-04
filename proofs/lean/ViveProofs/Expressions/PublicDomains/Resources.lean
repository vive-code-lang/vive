-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.PublicDomains.Projection
import ViveProofs.Ownership.Results.HostInputs
import ViveProofs.Scheduling.Lexical.Execute

/-!
# Public domain preservation for resource programs

The host binder supplies typed physical roles and canonical
host fields. Every reached supplier returns typed public roles
in the selected graph. The checked lexical contract on those
inputs gives the complete packet of the declared source type.
The physical publication and the named result in the host
report carry the same words.
-/
namespace ViveProofs.Expressions.PublicDomains
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Lexical (Packet Shape Encoding ABI)
open Vive.Compiler.Correspondence.Lexical.Results (Holds)
open ViveProofs.Scheduling.Lexical


open ViveProofs.Ownership.Results (ResultProof)
open ViveProofs.HostEntry (HostProducts)
open Lexical.Owned
open Lexical.Owned.Results.Physical (Support)

def resourceType (t : Resources.Text) (name : String) : Result Lexical.Shape := do
  let p ← t.program
  let some src := p.source name | throw "missing value declaration"
  Lexical.Shape.read src.types src.fn.result

private theorem resourceType_eq (r : ResultProof t name) :
    resourceType t name = Lexical.Shape.read r.selected.proof.src.types r.selected.proof.src.fn.result := by
  simp [resourceType,r.parsed,r.selected.proof.source,bind,Except.bind]

private def supported (r : ResultProof t name) (v : Resources.Verified original g name target) :=
  Support r.selected v.labels.workers v.worker.decl (Lexical.Owned.Results.HostValues.bound g.records v.worker.decl)

private def layout (r : ResultProof t name) (q : CheckedProc) :=
  ABI q (r.program.contracts name).first r.selected.proof.header.schema.width ∧
    Host.Layout.agrees (interface q.decl .packet) q.decl

private instance : Decidable (layout r q) := by unfold layout ABI; infer_instance
private instance : Decidable (HostProducts rs) := by unfold HostProducts; infer_instance
private instance (c : Lexical.Owned.Results.Selection p names name) : Decidable c.copyable := by
  unfold Lexical.Owned.Results.Selection.copyable
  infer_instance

private theorem publication {input g : Checked} (r : ResultProof txt name) (orig : txt.read name = .ok front)
    (v : Resources.Verified front g name target) (serial : g.procs.any Capabilities.usesSchedule = false)
    (prep : HostEntry.Prepared input target g v.worker) (typed : Typing.WellTyped g target notes)
    (forms : HostProducts g.records) (copy : r.selected.copyable) (abi : layout r v.worker) (sup : supported r v) :
    Statement (resourceType txt name) (interface v.worker.decl .packet) (.ok input) target anyInputs := by
  intro xs fuel policy rep regions _ run yes
  obtain ⟨args,mem,_,final,init,exec,report_⟩ := prep.invokes.mp run
  obtain ⟨raw,rfl⟩ := successful report_ yes
  rw [Host.ordinary serial] at exec
  have trace : Provider.Execution g policy Provider.closed (Machine.frame v.worker args) [] mem () (.returned true raw) final () :=
    Provider.Execution.of_exec exec
  let out := r.program.publicSlots name raw
  have emitted : Exact.Emits r.program name g policy Provider.closed v.worker args mem () true out final () := ⟨raw,trace,rfl⟩
  have inputs := init.typed forms typed v.selected
  have delivered := r.deliveredAt orig v inputs (Provider.closed_supplies _ _) emitted
  let inType := Lexical.Owned.Results.Physical.represents v.labels.workers.records r.selected.proof.src.types
  have accepted : r.selected.proof.accepts inType out := sup.establishes Lexical.Owned.Results.Physical.structural
    (by rw [v.records]; exact inputs) (ViveProofs.Ownership.Results.HostInputs.initial init) delivered
  obtain ⟨ws,values,valid⟩ := r.selected.packet_of_payload copy accepted (r.selected.size delivered)
  let view := (r.program.contracts name).projection
  have size : view.size = view.first + r.selected.proof.header.schema.width := by
    simp only [view,Exact.Signature.projection,r.selected.width.1,r.selected.width.2]
  have pu := projection (view := view) size values
  refine recorded (answer := some ws) abi.2 abi.1 pu ?_ report_ yes
  intro ws' eq
  cases Option.some.inj eq
  rwa [resourceType_eq r]

def resourceAt (r : ResultProof txt name) (orig : txt.read name = .ok front) (host : Host.Target input target) :
    Result (PublicDomains.Certificate (resourceType txt name) (.ok input) target) := do
  let g := host.graph
  let v ← Resources.verify front g (← host.names) name target
  if ready : g.procs.any Capabilities.usesSchedule = false ∧ HostProducts g.records ∧ r.selected.copyable ∧ layout r v.worker then
    let typed ← (Typing.certify g target).mapError (·.reason)
    let extra := Lexical.Owned.Results.HostValues.bound g.records v.worker.decl
    let proven ← Lexical.Owned.Results.Physical.support r.selected v.labels.workers v.worker.decl extra
    have h : host.proc = v.worker := Option.some.inj (host.prepared.resolved.symm.trans v.selected)
    return ⟨interface v.worker.decl .packet,publication r orig v ready.1 (h ▸ host.prepared) typed.property ready.2.1 ready.2.2.1 ready.2.2.2 proven⟩
  else throw "unsupported host result layout or execution route"

def resource (r : ResultProof txt name) (host : Host.Target input target) :
    Result (PublicDomains.Certificate (resourceType txt name) (.ok input) target) :=
  match orig : txt.read name with
  | .error why => .error why
  | .ok _ => resourceAt r orig host

end ViveProofs.Expressions.PublicDomains
