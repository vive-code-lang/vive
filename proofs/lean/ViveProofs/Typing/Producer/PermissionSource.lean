-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SharedProjection
import ViveProofs.Typing.Producer.Images

/-! A permission certificate can be specialized to a smaller fault set
    and interpreted in any of the producer's principal frame plans. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Requirements (Valid)

namespace PermissionProjection

structure Delivery (p : Checked) (support : Notes → Prop) : Prop where
  declared : ∀ plan q, q ∈ p.procs → ∀ v ∈ declaredUses (env p q.decl plan), Valid p.records v.1 v.2
  copies : ∀ plan q, q ∈ p.procs → body q → ∀ pc op y z, ProcFlow.Visited q.code pc →
    q.code[pc]? = some (.step op y z) → NoScopedCopies (env p q.decl plan) op
  actions : ∀ (n : Notes), support n →
    ∀ q ∈ p.procs, body q → ∀ pc ins, n.active q.decl.name pc → ProcFlow.Visited q.code pc → q.code[pc]? = some ins →
    ∀ pt, Local (env p q.decl n.plan) pt ins → ∀ v ∈ needs (env p q.decl n.plan) n q pc ins, Valid p.records v.1 v.2

def Covered (names : List String) (n : Notes) := ∀ x ∈ n.faulty, x ∈ Std.HashSet.ofList names
abbrev Rights (p : Checked) (names : List String) := Delivery p (Covered names)
abbrev Chosen (p : Checked) (names : List String) := Delivery p (fun n =>
  Covered names n ∧ Requirements.Visits p n ∧ Faults.collect p n = .ok n.faulty)

theorem Rights.chosen (r : Rights p names) : Chosen p names :=
  ⟨r.declared,r.copies,fun _ h => r.actions _ h.1⟩

theorem inferred (r : Requirements.Inference p [] seeds table)
    (no : p.methods = []) (nom : Typing.Nominals.Admitted p.records)
    (hs : ∀ q ∈ p.procs, Requirements.Header p.records q) (types : Images.Signatures p) :
    Rights p r.faults.names := by
  refine ⟨fun _ _ m _ h => r.declarations m (hs _ m) h,?_,?_⟩
  · intro plan q m b pc op y z visit hit
    have inputs := inferred_positions r hs (fun c hc => types c hc plan) nom m b
    exact (of_decide_eq_true (inputs.2 pc op y z visit hit)).2
  intro n sub q mem impl pc ins active visit hit _ _ _ h
  unfold Covered at sub
  rw [←r.report.2] at sub
  have impl_ : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using impl
  exact r.needs mem impl_ visit hit (r.settled no sub q mem pc ins impl_ active hit) h

theorem direct {o : Admission.Origin} (src : o.Produces raw mode excluded p)
    (off : Requirements.needsInference p = false) (nom : Typing.Nominals.Admitted p.records)
    (fields : ∀ r ∈ p.records, Nominal p.records r) (hd : ∀ q ∈ p.procs, Requirements.Header p.records q)
    (types : Images.Signatures p) : Rights p names := by
  refine ⟨fun _ _ m _ h => src.declaration_permits off hd m h,?_,?_⟩
  · intro plan q m b pc op y z live hit
    exact Primitive.copies nom (produced_primitives src plan q m b pc op y z live hit) (fun _ _ _ _ => Requirements.disabled_call off (fun c mc => types c mc plan))
  intro n _ q mem impl pc ins _ visit hit pt loc
  apply primitive_duties _ n q pc (Requirements.disposal off nom fields (types _ mem n.plan) mem)
  rintro op y z rfl
  refine ⟨fun same => Requirements.no_gate off mem (same ▸ hit),?_⟩
  exact Primitive.valid off nom fields (hd q mem) (fun d m => types d m n.plan) mem loc (produced_primitives src _ _ mem impl _ _ _ _ visit hit)

def Certified (p : Checked) := ∃ names, p.faultingProcs = .ok names ∧ Rights p names

theorem checked (accepted : Vive.Core.check raw = .ok p) (plain : Admission.Ordinary p) (ext : Requirements.External p) : Certified p := by
  obtain ⟨_,source⟩ := check_bodies accepted
  have nom := check_nominals accepted
  have sig := check_signatures accepted
  have hd := ext.headers source
  cases active : Requirements.needsInference p with
  | true =>
    obtain ⟨_,⟨supplied⟩⟩ := check_inference accepted plain active
    exact ⟨_,supplied.report.1,inferred supplied plain.1 nom hd sig⟩
  | false =>
    obtain ⟨_,run,_⟩ := Protocol.admitted accepted plain
    exact ⟨_,run,direct source active nom (admitted_nominal accepted).fields hd sig⟩

theorem rechecked {image : KeyLower.ConcreteImage} (accepted : image.recheck = .ok p)
    (plain : Admission.Ordinary p) (ext : Requirements.External p) (receipt : Protocol.Receipt p)
    (sig : Images.Signatures p) : Certified p := by
  obtain ⟨_,source⟩ := image.recheck_bodies accepted
  have nom := image.recheck_nominals accepted
  have hd := ext.headers source
  cases active : Requirements.needsInference p with
  | true =>
    obtain ⟨_,⟨supplied⟩⟩ := image.recheck_inference accepted plain active
    exact ⟨_,supplied.report.1,inferred supplied plain.1 nom hd sig⟩
  | false =>
    obtain ⟨_,run,_⟩ := receipt
    exact ⟨_,run,direct source active nom (rechecked_nominal accepted).fields hd sig⟩

end PermissionProjection

end ViveProofs.Typing.Producer
