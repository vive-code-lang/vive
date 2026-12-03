-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

/-! A winning provider is the last entry offering the requested
    binding. Specify its position in the original sequence, including
    the absence of any later provider for the same lookup. -/
namespace ViveProofs.Parser.Family
namespace Scope

def Empty (offers : β → Prop) := ∀ v, ¬offers v

def Prefer (a b : β → Prop) (v : β) := a v ∨ (Empty a ∧ b v)

def Absent (pick : α → β → Prop) (xs : List α) := ∀ x ∈ xs, Empty (pick x)

def Last (pick : α → β → Prop) (xs : List α) (v : β) :=
  ∃ left x right, xs = left ++ x::right ∧ pick x v ∧ Absent pick right

def Search (pick : α → β → Prop) (xs : List α) (base : β → Prop) (v : β) :=
  Last pick xs v ∨ (Absent pick xs ∧ base v)

theorem Last.cons_iff : Last pick (x::xs) v ↔ Last pick xs v ∨ (Absent pick xs ∧ pick x v) := by
  constructor
  · rintro ⟨left,a,ys,eq,yes,rest⟩
    cases left with
    | nil => cases eq; exact .inr ⟨rest,yes⟩
    | cons _ _ => exact .inl ⟨_,a,ys,(List.cons.inj eq).2,yes,rest⟩
  · rintro (⟨left,a,right,rfl,yes,rest⟩ | ⟨rest,yes⟩)
    · exact ⟨x::left,a,right,rfl,yes,rest⟩
    · exact ⟨[],x,_,rfl,yes,rest⟩

private theorem step : Search pick (x::xs) base v ↔ Search pick xs (Prefer (pick x) base) v := by
  have miss : Absent pick (x::xs) ↔ Absent pick xs ∧ Empty (pick x) := by simp [Absent,and_comm]
  simp only [Search,Prefer,Last.cons_iff,miss,and_assoc,or_assoc,and_or_left]

theorem Last.hit (h : Last pick xs v) : ∃ x ∈ xs, pick x v := by
  obtain ⟨_,x,_,rfl,yes,_⟩ := h; exact ⟨x,by simp,yes⟩

theorem choose {first second : Option α} :
    (first <|> second) = some v ↔ Prefer (first = some ·) (second = some ·) v := by
  cases first <;> simp [Prefer,Empty]

theorem Search.no_initial (unused : Empty base) : Search pick xs base v ↔ Last pick xs v := by
  simp only [Search,unused v,and_false,or_false]

theorem foldM {f : σ → α → Except String σ} {lookup : σ → β → Prop}
    (one : ∀ s x t, f s x = .ok t → ∀ v, lookup t v ↔ Prefer (pick x) (lookup s) v)
    (ok : xs.foldlM f s = .ok t) : lookup t v ↔ Search pick xs (lookup s) v := by
  induction xs generalizing s with
  | nil => cases ok; simp [Search,Last,Absent]
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u,yes,rest⟩ := Vive.Core.Result.bind_ok ok
    rw [ih rest,step]
    simp only [Search,one s x u yes]

theorem fold {f : σ → α → σ} {lookup : σ → β → Prop}
    (one : ∀ s x v, lookup (f s x) v ↔ Prefer (pick x) (lookup s) v) :
    lookup (xs.foldl f s) v ↔ Search pick xs (lookup s) v := by
  induction xs generalizing s with
  | nil => simp [Search,Last,Absent]
  | cons x xs ih => rw [List.foldl_cons,ih,step]; simp only [Search,one]

theorem iterate {xs : List α} {f : α → σ → Except String (ForInStep σ)} {lookup : σ → β → Prop}
    (ok : forIn xs s f = .ok t)
    (one : ∀ x s u, f x s = .ok u → ∃ next, u = .yield next ∧
      ∀ v, lookup next v ↔ Prefer (pick x) (lookup s) v) : lookup t v ↔ Search pick xs (lookup s) v := by
  induction xs generalizing s with
  | nil => cases ok; simp [Search,Last,Absent]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,add,rest⟩ := Vive.Core.Result.bind_ok ok
    obtain ⟨next,rfl,change_⟩ := one _ _ _ add
    rw [ih rest,step]
    simp only [Search,change_]

end Scope

end ViveProofs.Parser.Family
