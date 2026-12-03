-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Meta.Tactic.Simp.RegisterCommand
import Vive.Surface.Elaboration.Solver
import ViveProofs.Parser.Pass

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- Each resolved procedure annotation has a corresponding call edge. -/
def Covered (q : Problem) :=
  ∀ (site : Nat × Nat) (v : Var) (name : String),
    q.exprs[site]? = some (v, some (.procedure name)) → name ∈ q.calls

/-- Effects accumulate over a successful lexical traversal. -/
structure Change (q z : Problem) (scope : Prop) : Prop where
  task : z.task ↔ q.task ∨ scope
  calls : ∀ name ∈ q.calls, name ∈ z.calls
  covered : Covered q → Covered z

theorem Change.fixed (task : z.task = q.task) (calls : z.calls = q.calls) (exprs : z.exprs = q.exprs) :
    Change q z False :=
  ⟨by simp [task], by simp [calls], by simp [Covered, calls, exprs]⟩

theorem Change.refl (q : Problem) : Change q q False := .fixed rfl rfl rfl

theorem Change.then (a : Change q z p) (b : Change z u r) : Change q u (p ∨ r) :=
  ⟨by rw [b.task, a.task, or_assoc], fun n h => b.calls _ (a.calls n h), b.covered ∘ a.covered⟩

structure Records (scope : Prop) (p : Solve α) : Prop where
  success : Reads p q x z → Change q z scope

namespace Records

theorem pure (x : α) : Records False (pure x) := by
  constructor
  intro q _ _ h
  cases h
  exact .refl q

theorem get : Records False get := by
  constructor
  intro q _ _ h
  cases h
  exact .refl q

theorem lift (p : Except String α) : Records False (liftM p) := by
  constructor
  intro q _ _ h
  cases p <;> cases h
  exact .refl q

theorem error {event} : Records event (atSite (α := α) s c msg) := by
  constructor
  intro _ _ _ h
  cases h

theorem modify (f : Problem → Problem) (h : ∀ q, Change q (f q) event) :
    Records event (modify f) := by
  constructor
  intro q _ _ ok
  cases ok
  exact h q

theorem modifyGet (f : Problem → α × Problem) (h : ∀ q, Change q (f q).2 event) :
    Records event (modifyGet f) := by
  constructor
  intro q _ _ ok
  cases ok
  exact h q

theorem combine {m : Solve α} {f : α → Solve β} (hm : Records p m) (hf : ∀ a, Records r (f a)) :
    Records (p ∨ r) (m >>= f) := by
  constructor
  intro q x z h
  obtain ⟨a,_,l,k⟩ := (reads_bind ..).mp h
  exact (hm.success l).then ((hf a).success k)

theorem before {m : Solve α} {f : α → Solve β} (hm : Records False m) (hf : ∀ a, Records r (f a)) :
    Records r (m >>= f) := by simpa using combine hm hf

theorem after {m : Solve α} {f : α → Solve β} (hm : Records p m) (hf : ∀ a, Records False (f a)) :
    Records p (m >>= f) := by simpa using combine hm hf

theorem map {m : Solve α} (hm : Records p m) (f : α → β) : Records p (f <$> m) := by
  rw [← LawfulMonad.bind_pure_comp]
  exact after hm (fun _ => pure _)

theorem discard {m : Solve α} (hm : Records p m) : Records p (discard m) :=
  after hm (fun _ => pure _)

private theorem list_for' (xs : List α) (f : (x : α) → x ∈ xs → β → Solve (ForInStep β))
    (h : ∀ x mem b, Records False (f x mem b)) (b : β) :
    Records False (forIn' xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn'_nil]; exact pure _
  | cons x xs ih =>
    rw [List.forIn'_cons]
    refine before (h ..) ?_
    intro step
    cases step with
    | done => exact pure _
    | yield => exact ih _ (fun v mem b => h v _ b) _

theorem list_for (xs : List α) (f : α → β → Solve (ForInStep β))
    (h : ∀ x b, Records False (f x b)) (b : β) :
    Records False (forIn xs b f) :=
  list_for' xs (fun x _ => f x) (fun x _ b => h x b) b

theorem array_for' (xs : Array α) (f : (x : α) → x ∈ xs → β → Solve (ForInStep β))
    (h : ∀ x mem b, Records False (f x mem b)) (b : β) :
    Records False (forIn' xs b f) := by
  have loop := list_for' xs.toList (fun x mem => f x (by simpa using mem)) (fun x _ b => h x _ b) b
  rw [Array.forIn'_toList] at loop
  exact loop

theorem array_for (xs : Array α) (f : α → β → Solve (ForInStep β))
    (h : ∀ x b, Records False (f x b)) (b : β) :
    Records False (forIn xs b f) :=
  array_for' xs (fun x _ => f x) (fun x _ b => h x b) b

theorem reject {f : a → Solve β} : Records event (atSite s c msg >>= f) := by
  constructor
  intro _ _ _ h
  cases h

theorem choose {yes no : Solve α} [Decidable b] (h : Records event yes) (k : Records event no) :
    Records event (if b then yes else no) := by split <;> assumption

theorem dependent {b : Prop} {yes : b → Solve α} {no : ¬b → Solve α} [Decidable b]
    (h : ∀ p, Records event (yes p)) (k : ∀ p, Records event (no p)) :
    Records event (dite b yes no) := by split <;> apply_assumption

end Records

register_simp_attr effect_steps

/-- Compose local preservation facts over the control flow of a solver action. -/
scoped macro "scope_step" : tactic => `(tactic|
  first
    | (intro)
    | with_reducible apply Records.reject
    | with_reducible apply Records.choose
    | with_reducible apply Records.dependent
    | (simp only [effect_steps]; done)
    | with_reducible apply Records.before
    | with_reducible apply Records.modify
    | with_reducible apply Records.modifyGet
    | with_reducible apply Records.discard
    | with_reducible apply Records.map
    | with_reducible apply Records.list_for
    | with_reducible apply Records.array_for
    | with_reducible apply Records.array_for'
    | exact Change.fixed rfl rfl rfl
    | (simp only [*]; done)
    | with_reducible apply_assumption (config := { exfalso := false })
    | simp only
    | split)

scoped macro "preserves_scopes" : tactic => `(tactic| repeat' scope_step)

end ViveProofs.Effects.Generation
