-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Renaming
import Vive.Core.SourceScope.Visibility

/-! Recover the exact method-binding derivation used by ordinary and
    incremental Core admission, including the original scoped names
    before exclusive-slice lowering. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Result

def Scoped (scope : ProcedureScope) := ∃ ps stable extras base,
  ProcedureScope.bind ps stable = .ok base ∧ base.addImports extras = .ok scope

theorem Scoped.private_owner (scope_ : Scoped scope) (found : scope.resolve origin name kind = .ok d)
    (hidden : d.isPrivate) : d.origin = origin :=
  let ⟨_,_,_,_,first,more⟩ := scope_; (ProcedureScope.resolve_private first more found hidden).1

theorem Authorizes.private_owner (scope_ : Scoped scope) (h : Authorizes rs scope b n i m d) :
    (m.isPrivate → m.origin = b.origin) ∧ (d.isPrivate → d.origin = b.origin) :=
  ⟨scope_.private_owner h.method,scope_.private_owner h.target⟩

private theorem parallel (hit : Check.parallelProviders p headers = .ok q) : q.bindings = p.bindings := by
  have rule : Ensures (fun q => q.bindings = p.bindings) (Check.parallelProviders p headers) := by
    simp only [Check.parallelProviders,pure_bind]
    split
    · split <;> simp only [ensures_bind,ensures_pure] <;> intros <;> trivial
    · simp [ensures_pure]
  unfold Ensures at rule
  exact rule _ hit

private theorem lower (hit : Admission.lowerSlices mode p headers deps memo = .ok (q,workers,authored,residents)) :
    q.bindings = p.bindings ∧ ∀ a, authored = some a → Scoped a.scope := by
  simp only [Admission.lowerSlices] at hit
  split at hit
  · cases Except.ok.inj hit; simp
  simp only [ExclusiveSlices.lower,pure_bind] at hit
  split at hit
  · obtain ⟨base,bind_,hit⟩ := bind_ok hit
    obtain ⟨scope,visible,hit⟩ := bind_ok hit
    have ready : Scoped scope := ⟨_,_,_,_,bind_,visible⟩
    obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨⟨_,_⟩,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    exact ⟨rfl,fun _ e => by cases Option.some.inj e; exact ready⟩
  · cases Except.ok.inj hit; simp

def relocate (unit : Admission.BoundBodies) : String → String :=
  unit.authored.elim id (·.rename unit.scope)

structure Provenance (input : Program) (received : MethodTable) (unit : Admission.BoundBodies) : Prop where
  records : unit.source.records = input.records
  bindings : unit.source.bindings = input.bindings
  scope : Scoped unit.sourceScope
  authored : Methods.link unit.source unit.sourceScope received = .ok unit.sourceMethods
  rebased : Rebased (relocate unit) unit.sourceMethods unit.methods

theorem bound (hit : Admission.bindBodies p rechecking imports memo = .ok unit) :
    Provenance p imports.methods unit := by
  have kept := (Admission.bound_records hit).1
  unfold Admission.bindBodies at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,expanded,hit⟩ := bind_ok hit
  obtain ⟨⟨_,_,source,_⟩,lowered,hit⟩ := bind_ok hit
  obtain ⟨_,lexical,hit⟩ := bind_ok hit
  obtain ⟨scope,visible,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨methods,installed,hit⟩ := bind_ok hit
  obtain ⟨unchanged,original⟩ := lower lowered
  have inputs := unchanged.trans (parallel expanded)
  cases source with
  | none =>
    simp only [pure_bind] at hit
    cases Except.ok.inj hit
    exact ⟨kept,inputs,⟨_,_,_,_,lexical,visible⟩,installed,Rebased.id methods⟩
  | some a =>
    obtain ⟨_,converted,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    exact ⟨kept,inputs,original a rfl,installed,rename_methods converted⟩

namespace Provenance
variable (h : Provenance p imports unit)
include h

theorem choices (unique : imports.Unique) :
    Published unit.methods n i ↔ ∃ key item,
      (Derived p unit.sourceScope p.bindings key item ∨ Published imports key item) ∧
        relocate unit key = n ∧ item.rename (relocate unit) = i := by
  rw [h.rebased]
  simp only [authored_iff h.authored unique,Derived,Local,h.bindings,h.records]

theorem each (member : b ∈ p.bindings) :
    ∃ n item, Local p unit.sourceScope b n item ∧
      Published unit.methods (relocate unit n) (item.rename (relocate unit)) := by
  obtain ⟨n,i,rule,use_⟩ := all_local h.authored (h.bindings.symm ▸ member)
  refine ⟨n,i,by simpa [Local,h.records] using rule,(h.rebased _ _).mpr ⟨n,i,?_,rfl,rfl⟩⟩
  exact stored_in use_

end Provenance

theorem prepared (hit : Admission.prepareBindings p rechecking imports memo excludes = .ok out) :
    ∃ b, Admission.bindBodies p rechecking imports memo = .ok b ∧ Provenance p imports.methods b ∧
      out.sourceScope = b.sourceScope ∧ out.sourceMethods = b.sourceMethods ∧ out.checked.methods = b.methods := by
  obtain ⟨b,run,hit⟩ := bind_ok hit
  obtain ⟨⟨_,_⟩,_,last⟩ := bind_ok hit
  cases Except.ok.inj last
  refine ⟨b,run,bound run,rfl,rfl,?_⟩
  simp only [Methods.inherit_methods,ByteLiterals.intern_methods]

theorem checked {p : Program} (accepted : check p = .ok checked_) :
    ∃ b, Provenance p [] b ∧ checked_.methods = b.methods := by
  obtain ⟨_,ok,rfl⟩ := check_prepared accepted
  obtain ⟨b,_,facts,_,_,eq⟩ := prepared ok
  exact ⟨b,facts,eq⟩

end ViveProofs.Packages.Resolution
