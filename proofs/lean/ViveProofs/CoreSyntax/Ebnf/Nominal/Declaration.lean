-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Conditions
import ViveProofs.CoreSyntax.Ebnf.Nominal.Body
import ViveProofs.CoreSyntax.Ebnf.Nominal.Visibility
import ViveProofs.CoreSyntax.Physical.Nominal.Properties

/-! Every typed nominal declaration satisfying the checker’s host
    and allocator conditions derives from the maintained production. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Physical.Nominal (Modifiers Kind Source Read Produced build)
open Vive.Frontend (RecordSource)

private theorem extend (m : Modifiers) (k : Kind) : m.text k (n::ws) ++ ["\n"] = m.text k (n::(ws ++ ["\n"])) := by
  simp [Modifiers.text]

private theorem plain (h : Modifiers.allowed m k) (host : k = .host ∨ k = .owned) : m = .plain := by
  rcases host with rfl | rfl <;> cases m <;> simp_all [Modifiers.allowed]

private theorem symbols (ok : Approved (RecordSource.product raw m a fs rs)) : Symbols m.allocator := by
  intro x y chosen
  obtain ⟨one,two,_⟩ := ok.symbols ⟨x,y⟩ (by simp [RecordSource.product,chosen])
  exact ⟨one,two⟩

private theorem writtenDisposer (ok : Approved (RecordSource.product raw m a fs rs)) : Disposer m.disposer := by
  cases h : m.disposer with
  | none => rfl
  | some n =>
    cases via : Vive.Core.StorageProvider.worker? n with
    | some _ => simp [Disposer,via]
    | none =>
      have good := ok.dispose
      cases f : raw.disposerIssuer? <;> simpa [RecordSource.product,h,f,via] using good

private theorem descriptor (k : Kind) (owner : k = .owned → ps = [] ∧ fs = [])
    (h : Physical.Nominal.Borrowed (build path ln mods k n ps fs)) (start : fs = "vtable" :: ws) : k = .record := by
  cases k <;> simp_all [Kind.word,Physical.Nominal.Borrowed,build]

theorem Rules.declaration (r : Rules g) (src : Source path ln raw) (read : Physical.Nominal.Read scope raw out) (guards : Approved out) :
    Written g nominal (ln.words ++ ["\n"]) := by
  obtain ⟨mods,k,tail,allowed,words,s,fs,n,ps,rfl,label,closed,rfl⟩ := src
  rw [words,extend]
  cases read with
  | interface start info =>
    obtain ⟨_,_,ok,_⟩ := show Physical.Nominal.Interface _ _ _ _ from info
    have k' := descriptor k closed ok start
    subst k
    have p : ps = [] := ok.1
    have fixed : mods.movable = false := ok.2.2.2.2
    change fs = "vtable" :: _ at start
    subst fs
    subst ps
    exact (r.table allowed fixed (concrete label) (r.callbacks info)).grant (r.forms _ _ (by simp [shapes]))
  | data _ cut a value =>
    cases value with
    | variant yes arms_ =>
      have k' : k = .variant := by cases k <;> simp_all [build,Kind.word]
      subst k
      exact (r.taggedHeader allowed (r.tagged label cut a yes arms_)).grant (r.forms _ _ (by simp [shapes]))
    | product no fields_ _ =>
      cases k with
      | variant => exact (no rfl).elim
      | record =>
        have payload := r.ordinary label cut a fields_ (symbols guards) (writtenDisposer guards)
        exact (r.stored allowed payload).grant (r.forms _ _ (by simp [shapes]))
      | resource =>
        have payload := r.ordinary label cut a fields_ (symbols guards) (writtenDisposer guards)
        exact (r.resident allowed payload).grant (r.forms _ _ (by simp [shapes]))
      | host =>
        cases plain allowed (.inl rfl)
        have p : ps = [] := guards.concrete rfl
        subst ps
        exact (r.borrowed label cut a rfl fields_).grant (r.forms _ _ (by simp [shapes]))
      | owned =>
        cases plain allowed (.inr rfl)
        obtain ⟨rfl,rfl⟩ := closed rfl
        exact (r.owned label).grant (r.forms _ _ (by simp [shapes]))

theorem Rules.written (r : Rules g) (p : Produced scope path ln out) (guards : Approved out) :
    Written g nominal (ln.words ++ ["\n"]) := by
  obtain ⟨_,src,typed⟩ := p
  exact r.declaration src typed guards

end ViveProofs.CoreSyntax.Ebnf.Nominal
