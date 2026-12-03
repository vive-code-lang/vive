-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects

/-! A successful instruction transfer changes the occupancy of slots
    within the existing frame. Both outgoing arrays retain its width. -/
namespace Vive.Core.Check

private def same (n : Nat) (s : Live) := s.size = n
private def both (n : Nat) (s : Live × Live) := same n s.1 ∧ same n s.2

private def bothMut (n : Nat) (s : MProd Live Live) := same n s.fst ∧ same n s.snd

private structure Post (p : α → Prop) (r : Result α) : Prop where
  holds : ∀ x, r = .ok x → p x

private theorem ret_ok {p : α → Prop} (h : p x) : Post p (pure x) := by
  constructor
  intro y eq
  cases Except.ok.inj eq
  exact h

private theorem fail_ok {p : α → Prop} : Post p (.error why) := by constructor; intro _ h; cases h

private theorem through {a : Result α} {f : α → Result β} {mid : α → Prop}
    (h : Post mid a) (step : ∀ x, mid x → Post p (f x)) : Post p (a >>= f) := by
  cases a with
  | error why => exact fail_ok
  | ok x => exact step x (h.holds x rfl)

private theorem after {a : Result α} {f : α → Result β}
    (step : ∀ x, Post p (f x)) : Post p (a >>= f) := by
  cases a with
  | error _ => exact fail_ok
  | ok x => exact step x

private theorem fold {xs : List α} {f : β → α → Result β} (init : p base)
    (step : ∀ s x, p s → Post p (f s x)) : Post p (xs.foldlM f base) := by
  induction xs generalizing base with
  | nil => exact ret_ok init
  | cons x xs ih => exact through (step _ x init) (fun _ h => ih h)

private def kept (p : α → Prop) : ForInStep α → Prop
  | .done x | .yield x => p x

private theorem loop {xs : List α} {f : α → β → Result (ForInStep β)} (init : p base)
    (step : ∀ x s, p s → Post (kept p) (f x s)) : Post p (forIn xs base f) := by
  induction xs generalizing base with
  | nil => rw [List.forIn_nil]; exact ret_ok init
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply through (step x _ init)
    intro more good
    cases more with
    | done s => exact ret_ok good
    | yield s => exact ih good

private theorem size_fold {f : Live → α → Live} (xs : List α) (s : Live)
    (width : ∀ old x, (f old x).size = old.size) : (xs.foldl f s).size = s.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (width _ x)

private theorem either {a : Prop} [Decidable a] {x y : Result α}
    (yes : Post p x) (no : Post p y) : Post p (if a then x else y) := by
  split <;> assumption

local macro "shapes" n:term : tactic => `(tactic|
  repeat' first
    | apply ret_ok
    | apply fail_ok
    | apply through (mid := bothMut $n)
    | apply through (mid := both $n)
    | apply through (mid := same $n)
    | apply after
    | apply fold
    | apply loop
    | intro _
    | apply either
    | split
    | simp_all [same,both,bothMut,kept,size_fold,Array.set!])

set_option maxHeartbeats 0 in
private theorem transfer_shape (scope : TransferScope) (pc : Nat) (held : Nat → Bool) (s : Live) (op : Op) :
    Post (both s.size) (transfer scope pc held s op) := by
  dsimp only [transfer,moveFields,openPayload,openPositions]
  split <;> shapes s.size

theorem transfer_width (h : transfer scope pc held s op = .ok (yes,no)) :
    yes.size = s.size ∧ no.size = s.size :=
  (transfer_shape scope pc held s op).holds _ h

end Vive.Core.Check
