-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Simulation
import ViveProofs.Renderer.Profiles.Execution

/-! Lift the one- or two-step comparison through an arbitrary
    finite execution. In the reverse direction the ordinary
    program can have consumed the first half of a peeled latch.
    Its next action then matches the waiting hot action directly. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Foreign (Execution Host)
variable {host : Host σ} {hot cold : Program.State} {xs ys : List String}

theorem fromHot (u : Units xs ys) (run_ : Execution xs host hot start flag store final)
    (typed : Typed hot) (rel : Related hot cold) : Execution ys host cold start flag store final := by
  obtain ⟨_,rfl,ran⟩ := Profiles.toRight (system u) run_ ⟨typed,rel⟩
  exact ran

theorem fromCold (u : Units xs ys) (run_ : Execution ys host cold start flag store final)
    (typed : Typed hot) (rel : Related hot cold) : Execution xs host hot start flag store final :=
  Profiles.toLeft (system u) run_ ⟨typed,rel⟩

theorem runs_iff (u : Units xs ys) (typed : Typed hot) (rel : Related hot cold) :
    Execution xs host hot start flag store final ↔ Execution ys host cold start flag store final :=
  ⟨fun h => fromHot u h typed rel,fun h => fromCold u h typed rel⟩

end ViveProofs.Renderer.Peeling
