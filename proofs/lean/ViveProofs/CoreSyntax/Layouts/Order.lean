-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Clauses

/-! Source transformations preserving module, declaration and
    body ordinals relate the corresponding entries pointwise. -/
namespace ViveProofs.CoreSyntax.Layouts
open Header (bind_iff)

inductive Matches (rule : α → β → Prop) : List α → List β → Prop where
  | nil : Matches rule [] []
  | cons (h : rule a b) (tail : Matches rule xs ys) : Matches rule (a::xs) (b::ys)

theorem Matches.length (h : Matches rule xs ys) : xs.length = ys.length := by
  induction h <;> simp [*]

theorem Matches.index {i : Nat} (h : Matches rule xs ys) (hit : ys[i]? = some b) :
    ∃ a, xs[i]? = some a ∧ rule a b := by
  induction h generalizing i with
  | nil => simp at hit
  | cons one _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,one⟩
    | succ i => exact ih hit

theorem Matches.forward {i : Nat} (h : Matches rule xs ys) (hit : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ rule a b := by
  induction h generalizing i with
  | nil => simp at hit
  | cons one _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,one⟩
    | succ i => exact ih hit

theorem Matches.member (h : Matches rule xs ys) (found : b ∈ ys) : ∃ a ∈ xs, rule a b := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem found
  obtain ⟨a,where_,pair⟩ := h.index hit
  exact ⟨a,List.mem_of_getElem? where_,pair⟩

theorem Matches.target (h : Matches rule xs ys) (found : a ∈ xs) : ∃ b ∈ ys, rule a b := by
  induction h with
  | nil => cases found
  | cons one _ ih =>
    rcases List.mem_cons.mp found with rfl | tail
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨b,mem,pair⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem _ mem,pair⟩

theorem Matches.imp {r s : α → β → Prop} (h : Matches r xs ys) (f : ∀ a b, r a b → s a b) : Matches s xs ys := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (f _ _ one) ih

theorem Matches.refl {rule : α → α → Prop} (same : ∀ x, rule x x) (xs : List α) : Matches rule xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a _ ih => exact .cons (same a) ih

theorem Matches.trans (h : Matches r xs ys) (g : Matches r ys zs)
    (t : ∀ a b c, r a b → r b c → r a c) : Matches r xs zs := by
  induction h generalizing zs with
  | nil => cases g; exact .nil
  | cons u rest ih => cases g with | cons v next => exact .cons (t _ _ _ u v) (ih next)

theorem Matches.map {rule : α → β → Prop} {f : α → β} (ok : ∀ x, rule x (f x)) (xs : List α) : Matches rule xs (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (ok x) ih

theorem Matches.mapM {f : α → Except String β} (ok : ∀ x y, f x = .ok y → rule x y)
    (h : xs.mapM f = .ok ys) : Matches rule xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    simp only [List.mapM_cons,bind_iff,pure,Except.pure,Except.ok.injEq] at h
    obtain ⟨_,head,_,tail,rfl⟩ := h
    exact .cons (ok _ _ head) (ih tail)

theorem Matches.array {f : α → Except String β} (ok : ∀ x y, f x = .ok y → rule x y)
    (h : (xs : Array α).mapM f = .ok ys) : Matches rule xs.toList ys.toList := by
  apply Matches.mapM ok
  rw [←Array.toList_mapM,h]
  rfl

theorem Matches.mapM_iff {rule : α → β → Prop} {f : α → Except String β}
    (exact_ : ∀ a b, f a = .ok b ↔ rule a b) : (xs : List α).mapM f = .ok ys ↔ Matches rule xs ys := by
  constructor
  · exact Matches.mapM (fun a b => (exact_ a b).mp)
  · intro run
    induction run with
    | nil => rfl
    | cons step _ ih => simp [List.mapM_cons,(exact_ ..).mpr step,ih,pure,Except.pure,bind,Except.bind]

def Segments (rule : α → List β → Prop) (xs : List α) (ys : List β) :=
  ∃ parts, Matches rule xs parts ∧ parts.flatten = ys

theorem Segments.flatMapM_iff {rule : α → List β → Prop} {f : α → Except String (List β)}
    (exact_ : ∀ a b, f a = .ok b ↔ rule a b) : (xs : List α).flatMapM f = .ok ys ↔ Segments rule xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro yes; cases yes; exact ⟨[],.nil,rfl⟩
    · rintro ⟨_,run,rfl⟩; cases run; rfl
  | cons x xs ih =>
    simp only [List.flatMapM_cons,bind_iff,exact_,ih,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨_,head,_,⟨_,tail,rfl⟩,rfl⟩; exact ⟨_,.cons head tail,rfl⟩
    · rintro ⟨_,run,rfl⟩
      cases run with | cons first rest => exact ⟨_,first,_,⟨_,rest,rfl⟩,rfl⟩

end ViveProofs.CoreSyntax.Layouts
