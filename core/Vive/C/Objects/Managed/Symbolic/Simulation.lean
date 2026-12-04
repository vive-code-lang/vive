-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Through
import Vive.C.Objects.Managed.Choice

namespace Vive.C.Objects.Managed.Symbolic
inductive Agrees (make : α → β) : Action α → Action β → Prop
  | missed : Agrees make (.next none) t
  | next (h : Through make s u) : Agrees make (.next s) (.next u)
  | allocate (h : ∀ ok, Through make (f ok) (g ok)) : Agrees make (.allocate d f) (.allocate d g)

theorem Agrees.ask (h : ∀ ok, Through f (s ok) (t ok)) : Agrees f (Managed.ask d s) (Managed.ask d t) := by
  unfold Managed.ask
  split
  · exact .next (h true)
  · exact .allocate h

/-- Instantiate a complete symbolic decision tree. All internal
    states and raw terminal results may still mention parameters.
    The observer proves equality of each published result. -/
theorem transfer {f : α → β} {g : γ → δ} {step : α → Action α} {done_ : α → Option γ}
    {step' : β → Action β} {done' : β → Option δ} {observe : γ → Option ε} {observe' : δ → Option ε}
    (finish : ∀ x, done' (f x) = (done_ x).map g) (next : ∀ x, Agrees f (step x) (step' (f x)))
    (received : ∀ y,Through id (observe y) (observe' (g y)))
    (entry : Through f s t) (ok : ((explore step done_ fuel s).observe observe).complete) :
    (explore step' done' fuel t).observe observe' = (explore step done_ fuel s).observe observe := by
  induction fuel generalizing s t with
  | zero =>
    cases s <;> try contradiction
    rename_i a
    rw [entry rfl,explore,finish]
    cases h : done_ a with
    | none => simp [explore,Tree.observe,Tree.complete,h] at ok
    | some b =>
      cases v : observe b with
      | none => simp [explore,Tree.observe,Tree.complete,h,v] at ok
      | some y => simp [explore,h,Tree.observe,v,received b v]
  | succ k ih =>
    cases s <;> try contradiction
    rename_i a
    rw [entry rfl,explore,explore,finish]
    cases h : done_ a with
    | some b =>
      cases v : observe b with
      | none => simp [explore,Tree.observe,Tree.complete,h,v] at ok
      | some y => simp [Tree.observe,v,received b v]
    | none =>
      simp only [explore,h] at ok
      have ha := next a
      generalize step a = src at ha ok ⊢
      generalize step' (f a) = dst at ha ⊢
      cases ha with
      | missed => simp [explore,Tree.observe,Tree.complete] at ok
      | next h => exact ih h ok
      | allocate h =>
        obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
        simp [Tree.observe,ih (h true) yes,ih (h false) no]

end Vive.C.Objects.Managed.Symbolic
