-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Simulation

/-! Lift the one- or two-step comparison through an arbitrary
    finite execution. In the reverse direction the ordinary
    program can have consumed the first half of a peeled latch.
    Its next action then matches the waiting hot action directly. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Foreign (Execution Host)
variable {host : Host σ} {hot cold : Program.State} {xs ys : List String}

private inductive Sync (xs ys : List String) : Program.State → Program.State → Prop where
  | done : Sync xs ys (.returned ok s) (.returned ok s)
  | stuck : Sync xs ys .undefined .undefined
  | pending (one : Macro ys (Foreign.effect xs w cur hs) (Foreign.effect ys v other cs)) :
      Sync xs ys (.running w cur hs) (.running v other cs)

private theorem sync (u : Units xs ys) (type_ : Typed hot) (rel : Related hot cold) : Sync xs ys hot cold := by
  cases rel with
  | done => exact .done
  | undefined => exact .stuck
  | active p held stack => exact .pending (paired u p stack type_.1 held)

theorem fromHot (u : Units xs ys) (run_ : Execution xs host hot start flag store final)
    (typed : Typed hot) (rel : Related hot cold) : Execution ys host cold start flag store final := by
  induction run_ generalizing cold with
  | done => cases rel;exact .done
  | step first _ ih =>
    have good := supplied (ready typed) first
    cases sync u typed rel with
    | @pending _ _ _ w cur parents action =>
      generalize hc : Foreign.effect ys w cur parents = val at action
      cases action with
      | once direct =>
        obtain ⟨_,take,next⟩ := forward direct first
        exact .step (hc.symm ▸ take) (ih good next)
      | twice both =>
        obtain ⟨_,take,next⟩ := forward both first
        exact .step (.pure hc) (.step take (ih good next))

private theorem reverse (u : Units xs ys) (run_ : Execution ys host cold start flag store final)
    (typed : Typed hot) (rel : Sync xs ys hot cold) : Execution xs host hot start flag store final := by
  induction run_ generalizing hot with
  | done => cases rel; exact .done
  | step first _ ih =>
    cases rel with
    | pending relation =>
      generalize Foreign.effect ys _ _ _ = which at first relation
      cases relation with
      | once direct =>
        obtain ⟨_,take,next⟩ := backward direct first
        have alive := supplied (ready typed) take
        exact .step take (ih alive (sync u alive next))
      | twice pending =>
        cases first with
        | pure eq =>
          cases eq
          exact ih typed (.pending (.once pending))
        | query eq _ => cases eq

theorem fromCold (u : Units xs ys) (run_ : Execution ys host cold start flag store final)
    (typed : Typed hot) (rel : Related hot cold) : Execution xs host hot start flag store final :=
  reverse u run_ typed (sync u typed rel)

theorem runs_iff (u : Units xs ys) (typed : Typed hot) (rel : Related hot cold) :
    Execution xs host hot start flag store final ↔ Execution ys host cold start flag store final :=
  ⟨fun h => fromHot u h typed rel,fun h => fromCold u h typed rel⟩

end ViveProofs.Renderer.Peeling
