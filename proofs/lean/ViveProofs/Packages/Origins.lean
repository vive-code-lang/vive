-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Specialization

/-! Identify the authority for a provider in a linked package. Definitions
    take precedence over opaque imports. Structural key workers come from
    the independently generated library in the selection certificate. -/
namespace ViveProofs.Packages

open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

/-- Restrictions attached to the original declaration survive selection. -/
abbrev SameRestrictions (linked source : Proc) :=
  linked.foreignMode = source.foreignMode ∧ linked.providerEffect = source.providerEffect ∧
    linked.deadlockFree = source.deadlockFree

/-- The worker derives from a specific member of a contributing unit.
    A body carries its declared leaf. An opaque import carries the member's
    ABI and refusal policy, and only applies when body lookup fails. -/
def MemberProvider (units : List Package.Unit) (named : Selection.Names)
    (name : String) (q : CheckedProc) (provider : NativeLeaf) : Prop :=
  ∃ i, Selection.instanceOf named name = some i ∧ ∃ u ∈ units, ∃ m ∈ u.members,
    m.signature.name = i.name ∧ SameRestrictions q.decl m.signature ∧
      ((∃ raw, (Selection.packages units).definition i.name = some raw ∧
        m.body = some raw ∧ Selection.SameContract m.signature raw.decl ∧ m.signature.nativeLeaf = some provider) ∨
       ((Selection.packages units).definition i.name = none ∧
        (Selection.packages units).external i.name = some m ∧ m.body = none ∧
        provider = .linked ⟨m.abi, m.withoutRefusal⟩))

/-- A generated worker has a disjoint symbol and comes from the key library. -/
def DerivedProvider (named : Selection.Names) (library : Checked)
    (name : String) (q : CheckedProc) (provider : NativeLeaf) : Prop :=
  Selection.instanceOf named name = none ∧ ∃ worker, library.findProc? name = some worker ∧
    SameRestrictions q.decl worker.decl ∧ worker.decl.nativeLeaf = some provider

abbrev ProviderOrigin (units : List Package.Unit) (named : Selection.Names) (library : Checked)
    (name : String) (q : CheckedProc) (provider : NativeLeaf) :=
  MemberProvider units named name q provider ∨ DerivedProvider named library name q provider

/-- Track the declaration in an instantiated source worker through any
    linkage preserving the restrictions on that worker. -/
theorem declared_provider (cert : Selection.Validation (Selection.packages units) linked graph named root)
    (fromSource : cert.meaning.findProc? n = some source)
    (declared : source.decl.nativeLeaf = some provider) (same : SameRestrictions q.decl source.decl) :
    ProviderOrigin units named cert.keys.library n q provider := by
  obtain ⟨mode, effects, progress⟩ := same
  obtain ⟨key, original | derived⟩ := cert.origin fromSource
  · obtain ⟨i, raw, original⟩ := original
    have chosen : Selection.instanceOf named n = some i := key ▸ original.selected
    obtain ⟨_,_,layout,_⟩ := original.assembled
    rw [layout] at declared mode effects progress
    change raw.decl.nativeLeaf = some provider at declared
    change q.decl.foreignMode = raw.decl.foreignMode at mode
    change q.decl.providerEffect = raw.decl.providerEffect at effects
    change q.decl.deadlockFree = raw.decl.deadlockFree at progress
    have read : (Selection.packages units).read i.name = some raw := original.read
    cases lookup : (Selection.packages units).definition i.name with
    | some body =>
      simp [Selection.Inputs.read, lookup] at read
      subst body
      obtain ⟨u, owner, m, member, name, body, contract⟩ := Selection.package_member lookup
      have ⟨_, _, _, _, _, _, native, boundary⟩ := contract
      exact .inl ⟨i, chosen, u, owner, m, member, name,
        ⟨mode.trans boundary.1.symm, effects.trans boundary.2.1.1.symm, progress.trans boundary.2.1.2.symm⟩,
        .inl ⟨raw, lookup, body, contract, native.trans declared⟩⟩
    | none =>
      simp [Selection.Inputs.read, lookup] at read
      obtain ⟨m, imported, rfl⟩ := read
      obtain ⟨u, owner, member, name, empty⟩ := Selection.external_member imported
      exact .inl ⟨i, chosen, u, owner, m, member, name, ⟨mode, effects, progress⟩,
        .inr ⟨lookup, imported, empty, Option.some.inj declared.symm⟩⟩
  · rw [key] at derived
    exact .inr ⟨derived.1, source, derived.2, ⟨mode, effects, progress⟩, declared⟩

/-- The backward certificate contains the root and is closed over the calls
    in the linked code. This classifies every provider in that set. -/
theorem provider_origin (cert : Selection.Validation (Selection.packages units) linked graph named root)
    (inside : n ∈ cert.backward.names) (found : graph.findProc? n = some q)
    (leaf : q.decl.nativeLeaf = some provider) :
    ProviderOrigin units named cert.keys.library n q provider := by
  obtain ⟨_, source, selected, fromSource, pair⟩ := cert.backward.lookup n inside
  cases Option.some.inj (selected.symm.trans found)
  have declared := pair.header.2.1.symm.trans leaf
  obtain ⟨mode, ⟨effects, progress⟩, _⟩ := pair.header.2.2.1
  exact declared_provider cert fromSource declared ⟨mode,effects,progress⟩

abbrev LocalKeys (library : Checked) := ∀ q ∈ library.procs, q.decl.nativeLeaf = none

/-- When the library consists of local workers, every provider is a member. -/
theorem ProviderOrigin.of_local (origin : ProviderOrigin units named library n q provider)
    (local_ : LocalKeys library) : MemberProvider units named n q provider := by
  rcases origin with member | ⟨_, worker, selected, _, leaf⟩
  · exact member
  · rw [Checked.findProc?_eq] at selected
    rw [local_ worker (List.mem_of_find?_eq_some selected)] at leaf
    cases leaf

theorem local_keys_of_empty (cert : Selection.Validation src linked graph named root)
    (empty : cert.keys.requests = []) : LocalKeys cert.keys.library := by
  have generated := cert.generated
  simp [Selection.recipes, empty, pure, Except.pure] at generated
  simp [LocalKeys, ←generated]

end ViveProofs.Packages
