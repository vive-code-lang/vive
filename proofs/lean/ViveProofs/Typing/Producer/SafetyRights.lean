-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAdmission
import ViveProofs.Typing.Producer.SafetyActions
import ViveProofs.Typing.Producer.SafetyAgreement.Guards

/-! Read structural permissions from the safety graph used by the
    source compiler, including an unrelated dispatch table. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open KeyLower
open Requirements (Valid)

theorem delivered {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s visits) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Packages.Preparation.Targets g) (cb : Requirements.Callbacks g)
    (headers : ∀ q ∈ g.procs, Requirements.Header g.records q)
    (r : Requirements.Inference s visits seed table) : PermissionProjection.Chosen g names := by
  have stage_ := safety src stage keep targets
  have recs := (sourceGraph_workers keep).1.trans stage.records.symm
  constructor
  · intro plan q mem v h
    obtain ⟨a,found,frame⟩ := stage_ q mem
    have has := headers q mem
    have head : Requirements.Header s.records a := by
      rw [recs] at has
      obtain ⟨allow,ex⟩ := has
      rw [frame.decl] at allow ex
      exact ⟨allow,ex⟩
    have use : v ∈ declaredUses (env s a.decl plan) := by rw [←frame.decl]; exact h
    rw [recs]
    exact r.declarations (findDecl?_member found).1 head use
  · intro plan q mem impl pc op y z visit hit
    obtain ⟨a,found,frame⟩ := stage_ q mem
    obtain ⟨m,typed,inst⟩ := frame.scan pc _ visit hit
    have here : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
    have there : a.LocalBody := by unfold CheckedProc.LocalBody; rw [←frame.decl]; exact here
    have nom : Typing.Nominals.Admitted g.records := (sourceGraph_workers keep).1.symm ▸ check_nominals src
    let e := env g q.decl plan
    have valid (v : Permit) (claim : v ∈ usedBy e op) : Valid g.records v.1 v.2 := by
      have shape : m.Typed (env s a.decl plan).slots := by rw [←frame.decl]; exact typed
      have take : v ∈ usedBy (env s a.decl plan) (m.operation op) := by
        rw [remapped m shape (no_keys keep mem hit),used stage_ targets frame mem here visit hit]
        exact claim
      rw [recs]
      exact r.operation (findDecl?_member found).1 there (frame.visit visit) inst take
    obtain ⟨_,_,ps,all_⟩ := Requirements.authorizes nom (usedBy e op) valid
    exact ps.noScopedCopies all_
  intro n profile q mem impl pc ins active visit hit _ _ v need_
  obtain ⟨a,found,frame⟩ := stage_ q mem
  obtain ⟨m,typed,read_⟩ := frame.scan pc ins visit hit
  have inside := (findDecl?_member found).1
  have local_ : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
  have there : a.LocalBody := by unfold CheckedProc.LocalBody; rw [←frame.decl]; exact local_
  have call_ := guards src stage keep targets cb r profile.2.1 profile.2.2 q mem pc ins local_ active visit hit
  rw [frame.decl] at call_
  have use := needs_subset stage_ targets frame mem local_ visit
    (fun _ _ eq => r.gate_site inside (frame.gate visit eq)) typed hit (no_keys keep mem hit) need_
  rw [recs]
  exact r.needs inside there (frame.visit visit) read_ (covered m call_) use

theorem rights {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s visits) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Packages.Preparation.Targets g) (cb : Requirements.Callbacks g)
    (ext : Requirements.External unit.checked) (includes : Includes unit.checked s)
    (issued : Admission.Authorized s visits []) : PermissionProjection.Chosen g names := by
  obtain ⟨_,made⟩ := check_bodies src
  have hd := ext.headers made
  cases enabled : Requirements.needsInference s with
  | true =>
    obtain ⟨_,_,yes⟩ := issued
    obtain ⟨r,_⟩ := yes enabled
    apply delivered src stage keep targets cb _ r
    intro q mem
    rw [(sourceGraph_workers keep).1]
    exact hd q ((sourceGraph_workers keep).2.2 q mem).1
  | false =>
    have avail : PermissionProjection.Rights unit.checked names :=
      PermissionProjection.direct made (disabled stage.records includes enabled)
        (check_nominals src) (admitted_nominal src).fields hd (check_signatures src)
    exact (avail.selected (selection_reused keep) targets (fun _ h => h)).chosen

end ViveProofs.Typing.Producer.SafetyAgreement
