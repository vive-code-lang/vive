-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Binding
import Vive.Core.Result.Lists
import Std.Data.HashMap.Lemmas

namespace ViveProofs.CoreSyntax.Import
open Vive.Source
open Vive.Core.Result (bind_ok each forIn_inv)

/-- A successful constructor check separates the examined types from
    visible procedures. A byte layout can share a procedure name. -/
theorem checked_constructors (scope : FileNames)
    (ok : scope.checkConstructors calls owner visibility keys local_ = .ok ()) :
    ∀ ty ∈ keys.toList, calls.byteDeclaration? ty.2 = none →
      scope.procedures.contains ty.1 = false := by
  unfold FileNames.checkConstructors at ok
  split at ok
  · rename_i disjoint
    simp only [Bool.and_eq_true, List.all_eq_true] at disjoint
    rintro ⟨name,key⟩ ty _
    change scope.procedures.contains name = false
    cases present : scope.procedures.contains name
    · rfl
    have proc : name ∈ scope.procedures.keys := by
      simpa [Std.HashMap.mem_keys, Std.HashMap.mem_iff_contains] using present
    have selected := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp ty
    have absent := disjoint.2 name proc
    simp [Std.HashMap.contains_eq_isSome_getElem?,selected] at absent
  simp only [pure_bind] at ok
  obtain ⟨_,read,_⟩ := bind_ok ok
  rw [Std.HashMap.forIn_eq_forIn_toList] at read
  refine each read ?_
  rintro ⟨name,key⟩ prev ack ok
  dsimp only at ok
  split at ok
  · rename_i no
    cases Except.ok.inj ok
    simp only [Bool.and_eq_true] at no
    exact ⟨⟨_,rfl⟩,fun _ => by simpa using no.2⟩
  split at ok
  · rename_i layout
    cases Except.ok.inj ok
    refine ⟨⟨_,rfl⟩,?_⟩
    intro absent
    change calls.byteDeclaration? key = none at absent
    simp [absent] at layout
  repeat' first | contradiction | split at ok

/-- A file qualifier cannot capture an interface or value type. A wire
    descriptor may have the same name. -/
theorem checked_qualifiers (scope : ImportScope)
    (ok : scope.check units file owner shared own lexical descriptor = .ok ()) :
    ∀ site ∈ scope.sites.toList,
      lexical.protocols.contains site.1 = false ∧
      ∀ id, lexical.nominals[site.1]? = some id → descriptor id = true := by
  unfold ImportScope.check at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals
    try simp only [pure_bind] at ok
    obtain ⟨_,read,_⟩ := bind_ok ok
    rw [← Array.forIn_toList] at read
    refine each read ?_
    intro site prev ack ok
    split at ok
    · contradiction
    rename_i clean
    simp at clean
    cases ok
    exact ⟨⟨_,rfl⟩,clean.1,fun id hit => by simpa [hit] using clean.2⟩

/-- Selection checks the published identity at each local worker name.
    The empty suffix covers a direct selection. The others cover interfaces. -/
theorem checked_procedures (scope : ImportScope)
    (ok : scope.check units file owner shared own lexical descriptor = .ok ()) :
    ∀ d ∈ scope.selected.toList,
    let src := units.getD d.source {}
    ∀ suffix ∈ "" :: (src.protocols.getD d.name []).map ("_" ++ ·), ∀ target,
      src.procedures[d.name ++ suffix]? = some target →
      lexical.procedures[d.local_ ++ suffix]? = some target := by
  unfold ImportScope.check at ok
  obtain ⟨_,read,_⟩ := bind_ok ok
  rw [← Array.forIn_toList] at read
  refine each read ?_
  intro d prev ack ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  simp only [pure_bind] at ok
  split at ok
  · contradiction
  simp only [pure_bind] at ok
  obtain ⟨_,loop,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  refine ⟨⟨_,rfl⟩,each loop ?_⟩
  intro suffix _ b step
  split at step
  · contradiction
  split at step
  · next key lookup =>
      split at step
      · contradiction
      next equal =>
        cases Except.ok.inj step
        simp at equal
        refine ⟨⟨_,rfl⟩,?_⟩
        simp [lookup,equal]
  · next lookup =>
      cases Except.ok.inj step
      refine ⟨⟨_,rfl⟩,?_⟩
      intro target hit
      exact (lookup target hit).elim

/-- Supplying procedure parameters preserves every previously visible worker,
    including names imported by another file. -/
theorem composed_procedure (p : HeaderProviders) (start : Files) {file key target : String}
    (ok : p.compose start = .ok out)
    (before : (start.names.getD file {}).procedures[key]? = some target) :
    (out.names.getD file {}).procedures[key]? = some target := by
  unfold HeaderProviders.compose at ok
  obtain ⟨names,loop,done⟩ := bind_ok ok
  cases Except.ok.inj done
  rw [Std.HashMap.forIn_eq_forIn_toList] at loop
  refine forIn_inv loop (fun ns => (ns.getD file {}).procedures[key]? = some target) before ?_
  rintro ⟨peer,env⟩ _ acc b prev step
  dsimp only at step
  obtain ⟨_,_,step⟩ := bind_ok step
  split at step
  · cases Except.ok.inj step
    exact prev
  simp only [pure_bind] at step
  obtain ⟨scope,bindings,step⟩ := bind_ok step
  cases Except.ok.inj step
  change ((acc.insert peer scope).getD file {}).procedures[key]? = some target
  rw [Std.HashMap.getD_insert]
  split
  case isFalse => exact prev
  next eq =>
    rw [beq_iff_eq] at eq
    subst peer
    rw [Std.HashMap.forIn_eq_forIn_toList] at bindings
    refine forIn_inv bindings (fun ns => ns.procedures[key]? = some target) prev ?_
    rintro ⟨n,line⟩ _ ns b known ok
    dsimp only at ok
    split at ok
    · split at ok
      · contradiction
      · next worker found allowed =>
          cases Except.ok.inj ok
          change (ns.procedures.insert n worker)[key]? = some target
          by_cases same : n = key
          · subst n
            simp [known] at allowed
            simp [allowed]
          · simp [Std.HashMap.getElem?_insert, same, known]
    · contradiction
    · contradiction

end ViveProofs.CoreSyntax.Import
