-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Meta.Tactic.Simp.RegisterCommand
import ViveProofs.Parser.Pass

namespace ViveProofs.Effects.Generation

open Vive.Surface
open ViveProofs.Parser (Reads reads_bind)

theorem lifted {op : Except String α} (h : Reads (liftM op : Pass σ α) q v z) : op = .ok v := by
  cases op <;> cases h
  rfl

/-- Successive reads of a source-ordered collection. -/
inductive Sequence (f : α → Pass σ β) : List α → σ → List β → σ → Prop
  | nil : Sequence f [] q [] q
  | cons (head : Reads (f x) q y u) (tail : Sequence f xs u ys z) : Sequence f (x::xs) q (y::ys) z

namespace Sequence
variable {f : α → Pass σ β}

private theorem list (h : Reads (xs.mapM f) q ys z) : Sequence f xs q ys z := by
  induction xs generalizing ys q with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons,reads_bind] at h
    obtain ⟨y,u,first,rest⟩ := h
    obtain ⟨_,_,tail,done_⟩ := (reads_bind ..).mp rest
    cases done_
    exact .cons first (ih tail)

theorem array {xs : Array α} (h : Reads (xs.mapM f) q ys z) : Sequence f xs.toList q ys.toList z := by
  apply list
  rw [← Array.toList_mapM]
  exact (ViveProofs.Parser.reads_map ..).mpr ⟨ys,h,rfl⟩

theorem member (steps : Sequence f xs q ys z) (mem : b ∈ ys) : ∃ a ∈ xs, ∃ s t, Reads (f a) s b t := by
  induction steps with
  | nil => cases mem
  | cons head _ ih =>
    cases mem with
    | head => exact ⟨_,.head _,_,_,head⟩
    | tail _ rest =>
      obtain ⟨a,m,h⟩ := ih rest
      exact ⟨a,.tail _ m,h⟩

theorem project (steps : Sequence f xs q ys z) (view : α → γ) (image : β → γ)
    (law : ∀ {x q y z}, Reads (f x) q y z → image y = view x) : ys.map image = xs.map view := by
  induction steps with
  | nil => rfl
  | cons h _ ih => simp [law h,ih]

end Sequence

/-- A relation on the starting and finishing states of every successful pass. -/
structure Relates (r : σ → σ → Prop) (m : Pass σ α) : Prop where
  success : Reads m s x t → r s t

namespace Relates
variable {σ : Type} {r : σ → σ → Prop}

theorem pure [Std.Refl r] (x : α) : Relates r (pure x) := by
  constructor
  intro q _ _ h
  cases h
  exact Std.Refl.refl q

theorem get [Std.Refl r] : Relates r get := by
  constructor
  intro q _ _ h
  cases h
  exact Std.Refl.refl q

theorem lift [Std.Refl r] (p : Except String α) : Relates r (liftM p) := by
  constructor
  intro q _ _ h
  cases p <;> cases h
  exact Std.Refl.refl q

theorem modify (f : σ → σ) (h : ∀ q, r q (f q)) :
    Relates r (modify f) := by
  constructor
  intro q _ _ ok
  cases ok
  exact h q

theorem modifyGet (f : σ → α × σ) (h : ∀ q, r q (f q).2) :
    Relates r (modifyGet f) := by
  constructor
  intro q _ _ ok
  cases ok
  exact h q

theorem bind [Trans r r r] {m : Pass σ α} {f : α → Pass σ β} (h : Relates r m)
    (k : ∀ a, Relates r (f a)) : Relates r (m >>= f) := by
  constructor
  intro q x z ok
  obtain ⟨a,_,l,b⟩ := (reads_bind ..).mp ok
  exact Trans.trans (h.success l) ((k a).success b)

theorem map {m : Pass σ α} (h : Relates r m) (f : α → β) : Relates r (f <$> m) := by
  constructor
  intro q x z ok
  obtain ⟨_,read,_⟩ := (ViveProofs.Parser.reads_map ..).mp ok
  exact h.success read

theorem discard {m : Pass σ α} (h : Relates r m) : Relates r (discard m) := by
  constructor
  intro q x z ok
  obtain ⟨_,read⟩ := (ViveProofs.Parser.reads_discard ..).mp ok
  exact h.success read

theorem choose {yes no : Pass σ α} [Decidable b] (h : Relates r yes) (k : Relates r no) :
    Relates r (if b then yes else no) := by split <;> assumption

theorem dependent {b : Prop} {yes : b → Pass σ α} {no : ¬b → Pass σ α} [Decidable b]
    (h : ∀ p, Relates r (yes p)) (k : ∀ p, Relates r (no p)) :
    Relates r (dite b yes no) := by split <;> apply_assumption

variable [Std.Refl r] [Trans r r r]

private theorem list_for' (xs : List α) (f : (x : α) → x ∈ xs → β → Pass σ (ForInStep β))
    (h : ∀ x mem b, Relates r (f x mem b)) (b : β) :
    Relates r (forIn' xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn'_nil]; exact pure _
  | cons x xs ih =>
    rw [List.forIn'_cons]
    refine bind (h ..) ?_
    intro step
    cases step with
    | done => exact pure _
    | yield => exact ih _ (fun v mem b => h v _ b) _

theorem list_for (xs : List α) (f : α → β → Pass σ (ForInStep β))
    (h : ∀ x b, Relates r (f x b)) (b : β) :
    Relates r (forIn xs b f) :=
  list_for' xs (fun x _ => f x) (fun x _ b => h x b) b

theorem array_for' (xs : Array α) (f : (x : α) → x ∈ xs → β → Pass σ (ForInStep β))
    (h : ∀ x mem b, Relates r (f x mem b)) (b : β) :
    Relates r (forIn' xs b f) := by
  have loop := list_for' xs.toList (fun x mem => f x (by simpa using mem)) (fun x _ b => h x _ b) b
  rw [Array.forIn'_toList] at loop
  exact loop

theorem array_for (xs : Array α) (f : α → β → Pass σ (ForInStep β))
    (h : ∀ x b, Relates r (f x b)) (b : β) :
    Relates r (forIn xs b f) :=
  array_for' xs (fun x _ => f x) (fun x _ b => h x b) b

private theorem list_fold (xs : List α) (f : β → α → Pass σ β)
    (h : ∀ b a, Relates r (f b a)) (b : β) : Relates r (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact pure _
  | cons a xs ih => exact bind (h b a) ih

theorem array_fold (xs : Array α) (f : β → α → Pass σ β)
    (h : ∀ b a, Relates r (f b a)) (b : β) : Relates r (xs.foldlM f b) := by
  rw [← Array.foldlM_toList]
  exact list_fold xs.toList f h b

private theorem sequence (steps : Sequence f xs q ys z)
    (h : ∀ x ∈ xs, Relates r (f x)) : r q z := by
  induction steps with
  | nil => exact Std.Refl.refl _
  | cons head _ ih =>
    exact Trans.trans ((h _ (.head _)).success head) (ih (fun x mem => h x (.tail _ mem)))

theorem array_mapM (xs : Array α) (f : α → Pass σ β)
    (h : ∀ x ∈ xs, Relates r (f x)) : Relates r (xs.mapM f) :=
  ⟨fun ok => sequence (.array ok) (by simpa using h)⟩

end Relates

register_simp_attr effect_steps

/-- Compose local preservation facts over the control flow of a stateful action. -/
scoped macro "flow_step " law:ident : tactic => `(tactic|
  first
    | (intro)
    | with_reducible apply Relates.choose
    | with_reducible apply Relates.dependent
    | (simp only [effect_steps]; done)
    | with_reducible apply $law:ident
    | with_reducible apply Relates.modify
    | with_reducible apply Relates.modifyGet
    | with_reducible apply Relates.discard
    | with_reducible apply Relates.map
    | with_reducible apply Relates.list_for
    | with_reducible apply Relates.array_for
    | with_reducible apply Relates.array_for'
    | with_reducible apply Relates.array_mapM
    | (simp only [*]; done)
    | with_reducible apply_assumption (config := { exfalso := false })
    | simp only
    | split)

end ViveProofs.Effects.Generation
