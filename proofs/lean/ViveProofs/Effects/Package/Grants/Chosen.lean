-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Agreement

/-! A selected function at a public key present in a source unit
    has a representative in the forwarded output whose annotation
    carries the promised effect tokens. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Resolve (forwardedDecl)
open Physical (Present)
open Std (HashMap)

def InFile (units : Forwarding.Units) (n : String) := ∃ p d, Present units p d ∧ d.name.text = n

theorem InFile.local_ (has : InFile us n) (read : Physical.Original s us n fn) :
    ∃ p d, Present us p d ∧ d.name.text = n ∧ d.value = .function fn := by
  rcases read with ⟨a,hit,body⟩|⟨_,_,absent,_⟩
  · obtain ⟨mem,name⟩ := Physical.local_source hit
    obtain ⟨file,u,found,d,seen,rfl⟩ := Physical.entries_iff.mp mem
    exact ⟨_,_,⟨u,found,seen⟩,name,body⟩
  obtain ⟨p,d,⟨u,mem,seen⟩,eq⟩ := has
  exact (Physical.local_missing.mp absent _ (Physical.entries_iff.mpr ⟨p,u,mem,d,seen,rfl⟩) eq).elim

theorem Explicit.resolved {ds : Resolve.Declarations} {n : String} (ok : Explicit d fn)
    (slot : (ds.get! n).decl.value = .function fn) (res : Forward.Resolves (.shared headers) ds n out) :
    Explicit {d with value := .function out} out := by
  rcases ok with ⟨pub,ground⟩|ann
  · exact .inl ⟨pub,(res.implementation slot).1.trans ground⟩
  exact .inr (by rw [res.supplies (.supplied slot ann)]; exact ann)

theorem update (b : Physical.Batch s hdr us ds st ys) {n : String} {d : Decl}
    (name : d.name.text = n) (val : d.value = .function fn) (slot : (ds.get! n).decl.value = .function fn)
    (res : Forward.Resolves (.shared hdr) ds n g) : forwardedDecl st d = {d with value := .function g} := by
  cases hit : st.resolved[n]? with
  | some f => simp [forwardedDecl,name,hit,(b.memo.1 _ _ hit).unique res]
  | none =>
    simp only [forwardedDecl,name,hit]
    cases res with
    | direct read _ =>
      cases DeclValue.function.inj (slot.symm.trans read)
      rw [←val]
    | next read edge _ _ =>
      have has := b.memoized_iff.mpr ⟨_,_,_,read,edge⟩
      simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit] at has

def Witness (units : Forwarding.Units) (n : String) (tokens : Array Token) :=
  ∃ p d fn, Present units p d ∧ d.name.text = n ∧ d.value = .function fn ∧ Explicit d fn ∧ fn.effects.getD #[] = tokens

theorem chosen (h : ExplicitUnits s us) (coh : Coherent s) (b : Physical.Batch s hdr us ds st ys)
    (claim : Promise s n tokens) (has : InFile us n) (resolved : Forward.Resolves (.shared hdr) ds n fn) :
    Witness ys n tokens := by
  obtain ⟨f,slot,_⟩ := resolved.procedure
  obtain ⟨p,d,mem,eq,val⟩ := has.local_ (Physical.original b.declarations slot)
  have emitted := b.installs mem
  rw [update b eq val slot resolved] at emitted
  have marked := (h _ _ _ _ mem val (eq.symm ▸ claim)).2
  exact ⟨p,_,fn,emitted,eq,rfl,marked.resolved slot resolved,(h.agreed.table coh b.declarations).resolved resolved claim⟩

end ViveProofs.Effects.Package.Grants
