-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Called
import Vive.C.Scalar.Foreign.Export

/-! The same public wrapper binds the same values and publishes
    its local result through the same pointer. The two private
    bodies can use different instruction budgets. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {h c : Worker} {a : Adapter}

private def finish (a : Adapter) (i : Nat) (caller : Store) (x : Driver.Config σ) :=
  (a.finish i caller x.1.view,x.2)

private theorem complete {f : Nat → Driver.Config σ} :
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

private theorem body (u : Units hs cs) (p : Pair h c) (provider : Driver.Handler σ) (args : List Int) (s : σ) :
    let entered := fun w : Worker => Program.State.running w ⟨w.entry,w.storage args⟩ []
    (∃ n, finish a i caller (Driver.run provider hs n (entered h,s)) = (.returned flag out,t)) ↔
      ∃ n, finish a i caller (Driver.run provider cs n (entered c,s)) = (.returned flag out,t) := by
  intro init
  have eq : Driver.Together (init h,s) (init c,s) := by
    simp only [init,cells p]
    exact ⟨frames p .empty _,rfl⟩
  have typed : Typed (init h) := fresh h args
  rw [complete,complete]
  simp only [Driver.returns_iff provider u typed eq]

private theorem called (p : Pair h c) : a.Calls h ↔ a.Calls c := by rw [Adapter.Calls,Adapter.Calls,p.named,p.params]

theorem wrapper (u : Units hs cs) (p : Pair h c) :
    (∃ n, a.invoke h args i caller n hs = .returned flag out) ↔
      ∃ n, a.invoke c args i caller n cs = .returned flag out := by
  simp only [Adapter.invoke,Adapter.start,called p]
  by_cases bound : a.Calls c
  · simp only [if_pos bound]
    cases admitted (a.lookup args) a.checks with
    | none => rfl
    | some valid =>
      cases valid
      · rfl
      have eq := body (a := a) (i := i) (caller := caller) (flag := flag) (out := out) (t := ()) u p none args ()
      simpa [finish,Driver.run,Program.inUnit] using eq
  · simp only [if_neg bound]

theorem public_ {a b : Vive.C.Export} (u : Units a.unit.definitions b.unit.definitions)
    (last : a.unit.definitions.getLast? = b.unit.definitions.getLast?) (provider : Foreign.Service σ) :
    (∃ n, Foreign.runExport a provider args i caller n s = (.returned flag out,t)) ↔
      ∃ n, Foreign.runExport b provider args i caller n s = (.returned flag out,t) := by
  simp only [Foreign.runExport,last]
  cases b.unit.definitions.getLast?.bind Parser.parseAdapter with
  | none => rfl
  | some wrap =>
    simp only []
    have matched_ := resolver u wrap.target
    generalize Worker.resolve a.unit.definitions wrap.target = l at *
    generalize Worker.resolve b.unit.definitions wrap.target = r at *
    cases matched_ with
    | absent => rfl
    | @present h c pair =>
      simp only [Adapter.start,called pair]
      by_cases bound : wrap.Calls c
      · simp only [if_pos bound]
        cases admitted (wrap.lookup args) wrap.checks with
        | none => rfl
        | some valid =>
          cases valid
          · rfl
          exact body u pair (some provider) args s
      · simp only [if_neg bound]

end ViveProofs.Renderer.Peeling
