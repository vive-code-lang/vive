-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Reduction

namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference

open Confluence (Job)

theorem Move.translate {f : Action σ} {g : Action τ} {x y : τ} (r : Move f i t m u n)
    (leaf : ∀ a v, f a m = .ok (v,n) → g a x = .ok (v,y)) (same : m = n → x = y) : Move g i t x u y := by
  induction r with
  | act action_ => exact .act (leaf _ _ action_)
  | collect => rw [same rfl]; exact .collect
  | left chose _ ih => exact .left chose (ih leaf same)
  | right chose _ ih => exact .right chose (ih leaf same)

theorem Independent.translate {f : Action σ} {g : Action τ} (h : Independent f m t)
    (give : ∀ a b, Commute f a b m → Commute g a b n) : Independent g n t := by
  induction t with
  | live | done => trivial
  | join _ _ _ _ lh rh => exact ⟨lh h.1,rh h.2.1,fun a ha b hb => give _ _ (h.2.2 a ha b hb)⟩

namespace Choices

abbrev Family (α σ : Type) := α → Action σ
abbrev PairState (σ : Type) := Job × σ

variable {op : Family α σ}

def step (op : Family α σ) (i : Nat) (a : α) (x y : PairState σ) :=
  Move (op a) i x.1 x.2 y.1 y.2

def possible (op : Family α σ) (x y : PairState σ) := ∃ i a, step op i a x y

structure Free (op : Family α σ) (P : PairState σ → Prop) : Prop where
  closed : P x → possible op x y → P y
  clean : P x → Clean x.1
  flexible : P x → Flexible op x.2 x.1
  permit : P x → possible op x y → ∀ i a, ∃ z, step op i a x z

variable {P : PairState σ → Prop} (law : Free op P)
include law

private theorem at_first (loc : P x) (one : step op i a x u) (j : Nat) (b : α) :
    step op j a x u ∨ ∃ y w, step op j b x y ∧ step op j b u w ∧ step op i a y w := by
  obtain ⟨v,other⟩ := law.permit loc ⟨i,a,one⟩ j b
  have l := law.clean (law.closed loc ⟨i,a,one⟩)
  have r := law.clean (law.closed loc ⟨j,b,other⟩)
  rcases Move.reorder one other (law.flexible loc) l r with here | ⟨m,t,after,before⟩
  · exact .inl here
  · exact .inr ⟨v,(t,m),other,after,before⟩

/-- Reaching a given endpoint condition in one step is
    independent of the selector when the choice can vary. -/
def Retain (op : Family α σ) (P Q : PairState σ → Prop) :=
  ∀ {x u}, P x → possible op x u → Q u → ∀ j, ∃ a y, step op j a x y ∧ Q y

theorem Free.normal (last_ : Normal (possible op) last) : Retain op P (· = last) := by
  rintro x _ seen_ ⟨i,a,first⟩ rfl j
  rcases at_first law seen_ first j a with now | ⟨_,_,_,late,_⟩
  · exact ⟨_,_,now,rfl⟩
  · exact (last_ ⟨j,a,late⟩).elim

theorem Free.live : Retain op P (fun x => phase x.1 = .live) := by
  rintro x _ seen_ ⟨i,a,first⟩ live_ j
  rcases at_first law seen_ first j a with now | ⟨_,_,now,_,next_⟩
  · exact ⟨_,_,now,live_⟩
  · exact ⟨_,_,now,Move.live next_⟩

/-- Pull the desired actor's first step to the front,
    carrying along its original choice. -/
theorem Free.pull (retain : Retain op P Q) (loc : P x) (first_ : possible op x u) (tail : Chain (possible op) u n last)
    (aim : Q last) (j : Nat) :
    ∃ a y z, step op j a x y ∧ Chain (possible op) y n z ∧ Q z := by
  induction tail generalizing x with
  | stop =>
    obtain ⟨a,y,h,q⟩ := retain loc first_ aim j
    exact ⟨a,y,y,h,.stop,q⟩
  | next next_ rest ih =>
    obtain ⟨b,v,z,front,rem,h⟩ := ih (law.closed loc first_) next_ aim
    obtain ⟨i,a,one⟩ := first_
    rcases at_first law loc one j b with now | ⟨_,w,first',late,moved⟩
    · exact ⟨_,_,_,now,.next next_ rest,aim⟩
    · have eq : w = v := Prod.ext (Move.unique late front).1 (Move.unique late front).2
      subst v
      exact ⟨_,_,z,first',.next ⟨i,a,moved⟩ rem,h⟩

theorem Free.redirect (loc : P x) (first_ : possible op x u) (tail : Chain (possible op) u n last)
    (final_ : Normal (possible op) last) (j : Nat) :
    ∃ a y, step op j a x y ∧ Chain (possible op) y n last := by
  obtain ⟨_,_,_,one,rest,rfl⟩ := law.pull (law.normal final_) loc first_ tail rfl j
  exact ⟨_,_,one,rest⟩

inductive Route (op : Family α σ) : PairState σ → List Nat → PairState σ → Prop
  | stop : Route op x [] x
  | next (first_ : step op i a x y) (more : Route op y ticks z) : Route op x (i::ticks) z

theorem Free.arrive (retain : Retain op P Q) (loc : P x) (chain : Chain (possible op) x ticks.length last)
    (aim : Q last) : ∃ z, Route op x ticks z ∧ Q z := by
  induction ticks generalizing x last with
  | nil => cases chain; exact ⟨_,.stop,aim⟩
  | cons i ts ih =>
    cases chain with
    | next one more =>
      obtain ⟨a,y,_,step_,tail,q⟩ := law.pull retain loc one more aim i
      obtain ⟨z,arrived,final_⟩ := ih (law.closed loc ⟨i,a,step_⟩) tail q
      exact ⟨z,.next step_ arrived,final_⟩

/-- The endpoint and path length survive any selector order
    when choices are free to follow their original actors. -/
theorem Free.route (loc : P x) (chain : Chain (possible op) x ticks.length last)
    (final_ : Normal (possible op) last) : Route op x ticks last := by
  obtain ⟨_,path,rfl⟩ := law.arrive (law.normal final_) loc chain rfl
  exact path

end Choices

end ViveProofs.Concurrency.Interference
