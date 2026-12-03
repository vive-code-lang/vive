-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Called
import ViveProofs.Renderer.Profiles.Wrapped

/-! The same public wrapper binds the same values and publishes
    its local result through the same pointer. The two private
    bodies can use different instruction budgets. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {h c : Worker} {a : Adapter}

open Profiles (finish complete)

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

theorem fits (u : Units hs cs) (p : Pair h c) : Profiles.FitsWrapper hs cs h c a args := by
  refine ⟨called p,?_⟩
  intro _ _ provider s _ _ _ _ _
  exact body u p provider args s

theorem wrapper (u : Units hs cs) (p : Pair h c) :
    (∃ n, a.invoke h args i caller n hs = .returned flag out) ↔
      ∃ n, a.invoke c args i caller n cs = .returned flag out :=
  Profiles.wrapper (fits u p)

theorem public_ {a b : Vive.C.Export} (u : Units a.unit.definitions b.unit.definitions)
    (last : a.unit.definitions.getLast? = b.unit.definitions.getLast?) (provider : Foreign.Service σ) :
    (∃ n, Foreign.runExport a provider args i caller n s = (.returned flag out,t)) ↔
      ∃ n, Foreign.runExport b provider args i caller n s = (.returned flag out,t) :=
  Profiles.public_ u last (fun _ _ _ _ p => fits u p) provider

end ViveProofs.Renderer.Peeling
