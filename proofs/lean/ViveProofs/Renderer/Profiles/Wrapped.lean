-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter
import ViveProofs.Renderer.Profiles.Unit
import ViveProofs.Renderer.Profiles.Costs
import Vive.C.Scalar.Foreign.Export

/-! A common proof for paired C wrappers. The argument guards are
    identical. The private worker bodies may differ in their control
    or layout if they publish the same final status and caller store. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {h c : Worker} {a : Adapter}

def finish (a : Adapter) (i : Nat) (caller : Store) (x : Driver.Config σ) :=
  (a.finish i caller x.1.view,x.2)

theorem complete {f : Nat → Driver.Config σ} :
    (∃ n, finish a i caller (f n) = (.returned ok out,t)) ↔
      ∃ b store, (∃ n, f n = (.returned b store,t)) ∧ a.finish i caller (.returned b store) = .returned ok out := by
  constructor
  · rintro ⟨n,h⟩
    cases seen : f n with
    | mk status final =>
      rw [seen] at h
      have eq : final = t := (Prod.mk.inj h).2
      subst final
      cases status with
      | running | undefined => cases h
      | returned b store => exact ⟨b,store,⟨n,seen⟩,(Prod.mk.inj h).1⟩
  · rintro ⟨_,_,⟨n,h⟩,last⟩
    exact ⟨n,by simp [h,finish,Program.State.view,last]⟩

abbrev entered (w : Worker) (args : List Int) := Program.State.running w ⟨w.entry,w.storage args⟩ []

structure FitsWrapper (hs cs : List String) (h c : Worker) (a : Adapter) (args : List Int) : Prop where
  called : a.Calls h ↔ a.Calls c
  body : a.Calls c → ∀ {σ : Type} (provider : Driver.Handler σ) (s t : σ) (i : Nat) (caller : Store) (b : Bool) (out : Store),
    (∃ n, finish a i caller (Driver.run provider hs n (entered h args,s)) = (.returned b out,t)) ↔
      ∃ n, finish a i caller (Driver.run provider cs n (entered c args,s)) = (.returned b out,t)

theorem wrapper (p : FitsWrapper hs cs h c a args) :
    (∃ n, a.invoke h args i caller n hs = .returned flag out) ↔
      ∃ n, a.invoke c args i caller n cs = .returned flag out := by
  simp only [Adapter.invoke,Adapter.start,p.called]
  by_cases bound : a.Calls c
  · simp only [if_pos bound]
    cases admitted (a.lookup args) a.checks with
    | none => rfl
    | some valid =>
      cases valid
      · rfl
      have eq := p.body bound none () () i caller flag out
      simpa [finish,Driver.run,Program.inUnit,entered] using eq
  · simp only [if_neg bound]

theorem public_ {a b : Vive.C.Export} (u : Definitions offer a.unit.definitions b.unit.definitions)
    (last : a.unit.definitions.getLast? = b.unit.definitions.getLast?)
    (fits : ∀ wrap, b.unit.definitions.getLast?.bind Parser.parseAdapter = some wrap →
      ∀ h c, Pair h c offer → FitsWrapper a.unit.definitions b.unit.definitions h c wrap args)
    (provider : Foreign.Service σ) :
    (∃ n, Foreign.runExport a provider args i caller n s = (.returned flag out,t)) ↔
      ∃ n, Foreign.runExport b provider args i caller n s = (.returned flag out,t) := by
  simp only [Foreign.runExport,last]
  cases parsed : b.unit.definitions.getLast?.bind Parser.parseAdapter with
  | none => rfl
  | some wrap =>
    simp only []
    have matched_ := resolver u wrap.target
    generalize Worker.resolve a.unit.definitions wrap.target = l at *
    generalize Worker.resolve b.unit.definitions wrap.target = r at *
    cases matched_ with
    | absent => rfl
    | @present h c pair =>
      have match_ := fits wrap parsed h c pair
      simp only [Adapter.start,match_.called]
      by_cases bound : wrap.Calls c
      · simp only [if_pos bound]
        cases admitted (wrap.lookup args) wrap.checks with
        | none => rfl
        | some valid =>
          cases valid
          · rfl
          exact match_.body bound (some provider) s t i caller flag out
      · simp only [if_neg bound]

end ViveProofs.Renderer.Profiles
