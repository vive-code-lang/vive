-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Defaults
import ViveProofs.Packages.Resolution.Renaming
import Vive.Core.SourceScope.Visibility
import Vive.Core.ExclusiveSlices.Emission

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

private theorem located (s : ProcedureScope) :
    s.resolve origin key kind = .ok d ↔
      (s.locals[(origin,key)]? <|> s.publics[key]?) = some d := by
  cases a : s.locals[(origin,key)]? <;> cases b : s.publics[key]? <;>
    simp [ProcedureScope.resolve,a,b,pure,Except.pure,bind,Except.bind]
  split <;> intro bad <;> contradiction

private theorem keep {P : σ → Prop} {xs : List α} {init : σ} {f : α → σ → Id (ForInStep σ)}
    (h : P init) (ok : ∀ x ∈ xs, ∀ s, P s → ∃ y, f x s = .yield y ∧ P y) :
    P (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨y,hy,hp⟩ := ok x List.mem_cons_self init h
    rw [List.forIn_cons,hy]
    exact ih hp (fun a mem => ok a (List.mem_cons_of_mem _ mem))

private abbrev AliasState :=
  MProd (Std.HashSet String) (MProd (Std.HashMap (String × String) Proc) (Std.HashMap String Proc))

/-- The principal worker keeps its authored frame and lookup spelling. -/
def SliceName (slices : List SliceInterface) (origin key : String) (d : Proc) :=
  ∃ s ∈ slices, s.entries.lookup "" = some d.name ∧ d = {s.source with name := d.name} ∧
    if d.isPrivate then (d.origin,s.source.name.takeWhile (· != '@')) = (origin,key)
    else s.source.name = key

/-- Resolve against the original scope or recover the issuing slice. -/
theorem alias_origin (hit : (Admission.methodScope scope slices).resolve origin key kind = .ok d) :
    SliceName slices origin key d ∨ scope.resolve origin key kind = .ok d := by
  rw [located] at hit ⊢
  let P := fun s : AliasState =>
    (s.snd.fst[(origin,key)]? <|> s.snd.snd[key]?) = some d →
      SliceName slices origin key d ∨ (scope.locals[(origin,key)]? <|> scope.publics[key]?) = some d
  revert hit
  unfold Admission.methodScope
  split
  · exact Or.inr
  · dsimp only [Id.run,bind,pure]
    apply keep (P := P)
    · exact Or.inr
    intro s member old saved
    dsimp only
    split
    · rename_i principal registered
      split <;> refine ⟨_,rfl,?_⟩ <;> dsimp only [P] <;> rw [Std.HashMap.getElem?_insert]
      · rename_i hidden
        split
        · rename_i eq
          intro chosen
          cases Option.some.inj chosen
          exact .inl ⟨s,member,registered,rfl,by rw [if_pos hidden]; exact eq_of_beq eq⟩
        · exact saved
      · rename_i pub
        split
        · rename_i eq
          cases old_ : old.snd.fst[(origin,key)]?
          · intro chosen
            cases Option.some.inj chosen
            exact .inl ⟨s,member,registered,rfl,by rw [if_neg pub]; exact eq_of_beq eq⟩
          · simpa [P,old_] using saved
        · exact saved
    · exact ⟨_,rfl,saved⟩

theorem Scoped.method_owner (base : Scoped scope)
    (hit : (Admission.methodScope scope slices).resolve origin key kind = .ok d)
    (hidden : d.isPrivate) : d.origin = origin := by
  rcases alias_origin hit with ⟨_,_,_,_,own⟩ | prior
  · rw [if_pos hidden] at own
    exact (Prod.mk.inj own).1
  · exact base.private_owner prior hidden

theorem Authorizes.private_owner (scope_ : Scoped scope)
    (h : Authorizes rs (Admission.methodScope scope slices) b n i m d) :
    (m.isPrivate → m.origin = b.methodIssuer?.getD b.origin) ∧
    (d.isPrivate → d.origin = b.targetIssuer?.getD b.origin) := by
  have owner {name issuer q} (found : (Admission.methodScope scope slices).resolveBinding b.origin name issuer = .ok q)
      (hidden : q.isPrivate) : q.origin = issuer.getD b.origin := by
    cases issuer with
    | none => exact scope_.method_owner found hidden
    | some _ => exact (ProcedureScope.resolveAt_private (site := b.origin) found).1
  exact ⟨owner h.method,owner h.target⟩

private theorem lower (hit : Admission.lowerSlices mode p headers deps memo = .ok (q,workers,authored,residents)) :
    q.bindings = p.bindings ∧ ∀ a, authored = some a → Scoped a.scope := by
  simp only [Admission.lowerSlices] at hit
  split at hit
  · cases Except.ok.inj hit; simp
  cases ExclusiveSlices.emission hit with
  | unchanged => simp
  | expanded _ _ bind_ visible =>
    refine ⟨rfl,?_⟩
    intro _ eq
    cases Option.some.inj eq
    exact ⟨_,_,_,_,bind_,visible⟩

def relocate (unit : Admission.BoundBodies) : String → String :=
  unit.authored.elim id (·.rename unit.scope)

structure Provenance (input : Program) (received : MethodTable) (unit : Admission.BoundBodies)
    (slices : List SliceInterface := []) : Prop where
  records : unit.source.records = input.records
  bindings : unit.source.bindings = input.bindings
  scope : Scoped unit.sourceScope
  authored : Methods.link unit.source (Admission.methodScope unit.sourceScope slices) received = .ok unit.sourceMethods
  rebased : Rebased (relocate unit) unit.sourceMethods unit.methods

theorem bound (hit : Admission.bindBodies p rechecking imports memo = .ok unit) :
    Provenance p imports.methods unit imports.slices := by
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
  have inputs := unchanged.trans (Check.parallel_bindings expanded)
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
variable (h : Provenance p imports unit slices)
include h

theorem choices (unique : imports.Unique) :
    Published unit.methods n i ↔ ∃ key item,
      (Derived p (Admission.methodScope unit.sourceScope slices) p.bindings key item ∨ Published imports key item) ∧
        relocate unit key = n ∧ item.rename (relocate unit) = i := by
  rw [h.rebased]
  simp only [authored_iff h.authored unique,Derived,Local,h.bindings,h.records]

theorem each (member : b ∈ p.bindings) :
    ∃ n item, Local p (Admission.methodScope unit.sourceScope slices) b n item ∧
      Published unit.methods (relocate unit n) (item.rename (relocate unit)) := by
  obtain ⟨n,i,rule,use_⟩ := all_local h.authored (h.bindings.symm ▸ member)
  refine ⟨n,i,by simpa [Local,h.records] using rule,(h.rebased _ _).mpr ⟨n,i,?_,rfl,rfl⟩⟩
  exact stored_in use_

end Provenance

theorem prepared (hit : Admission.prepareBindings p rechecking imports memo = .ok out) :
    ∃ b, Admission.bindBodies p rechecking imports memo = .ok b ∧ Provenance p imports.methods b imports.slices ∧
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
