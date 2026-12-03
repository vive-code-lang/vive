-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.State

/-! Protocol steps include waiting, transmission and cancellation. Bank
    steps include updating the allocator and releasing the frame. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation World Task)

theorem protocol (s : Activations p names a b)
    (yes : Site p names a.frame.proc b.frame.proc i j)
    (no : Site p names a.frame.proc b.frame.proc k l) :
    Advance p names Eq (Scheduler.runProtocol cfg a w op i k) (Scheduler.runProtocol cfg b w op j l) := by
  cases s with
  | at_ here saved =>
    unfold Scheduler.runProtocol
    dsimp only
    split
    case' h_1 => apply Results.shared; intro _
    all_goals
      simp only [pure_bind]
      split
      · rfl
      · exact ⟨.active (.at_ here saved),rfl⟩
      · rename_i ok next shared _
        cases ok
        · exact ⟨.active (.at_ no saved),rfl⟩
        · simp only [↓reduceIte]
          first
          | exact ⟨.active (.at_ yes saved),rfl⟩
          | split
            · exact ⟨.active (.at_ yes saved),rfl⟩
            · rfl

/-- The cleanup loop tests the same type and retention flag at each
    physical position. The slot names can have different spellings. -/
private theorem mappedLoop {α β σ : Type} {xs ys : List α} {f g : α → β}
    {left right : α → σ → Result (ForInStep σ)} {initial : σ}
    (same : xs.map f = ys.map g)
    (step : ∀ x y s, f x = g y → left x s = right y s) :
    (forIn xs initial left : Result σ) = forIn ys initial right := by
  induction xs generalizing ys initial with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨h,t⟩ := List.cons.inj same
      rw [List.forIn_cons,List.forIn_cons,step _ _ _ h]
      simp only [ih t]

theorem bank (s : Activations p names a b)
    (yes : Site p names a.frame.proc b.frame.proc i j)
    (no : Site p names a.frame.proc b.frame.proc k l) :
    Advance p names Eq (Scheduler.runBank cfg a w op i k) (Scheduler.runBank cfg b w op j l) := by
  cases s with
  | at_ here saved =>
    unfold Scheduler.runBank
    dsimp only
    split
    · rename_i ok rows _
      cases ok
      · exact ⟨.active (.at_ no saved),rfl⟩
      · simp only [↓reduceIte]
        cases op
        case cleanup =>
          apply Results.same
          · apply mappedLoop here.body.header.2.2.2
            rintro ⟨u,h⟩ ⟨v,t⟩ state eq
            simp only [Prod.mk.injEq] at eq
            obtain ⟨rfl,ty,keep⟩ := eq
            rw [ty,keep]
          · intro state
            exact ⟨.active (.at_ yes saved),rfl⟩
        all_goals
          simp only [pure_bind]
          repeat' first | exact ⟨.active (.at_ yes saved),rfl⟩ | rfl | contradiction | split
    · rfl

end Vive.Compiler.Correspondence.Scheduling
