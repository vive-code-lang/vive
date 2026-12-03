-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Flow

namespace Vive.Core.Reference.BankLifetime
namespace Table

variable {s t a b c : Table} {n m : Nat}

theorem Flow.left (flow : Flow a n b m) (tail : Table) :
    Flow (pair a tail) n (pair b tail) m := flow.join (.same _ _)

theorem Flow.right (head : Table) (flow : Flow a n b m) :
    Flow (pair head a) n (pair head b) m := (Flow.same _ _).join flow

theorem Flow.pullback (from_ : t.Index → s.Index) (unique : ∀ i j, from_ i = from_ j → i = j)
    (get : ∀ i, s.get (from_ i) = t.get i) : Flow s n t n :=
  .reindex (fun i j => i = from_ j) (fun _ _ _ p q => unique _ _ (p.symm.trans q))
    (fun j y at_ => ⟨from_ j,y,(get j).trans at_,rfl,.same _ _⟩)

private def group : α ⊕ (β ⊕ γ) → (α ⊕ β) ⊕ γ
  | .inl x => .inl (.inl x)
  | .inr (.inl y) => .inl (.inr y)
  | .inr (.inr z) => .inr z

private def nest : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ)
  | .inl (.inl x) => .inl x
  | .inl (.inr y) => .inr (.inl y)
  | .inr z => .inr (.inr z)

theorem Flow.assoc : Flow (pair (pair a b) c) n (pair a (pair b c)) n := by
  have back (i : a.Index ⊕ (b.Index ⊕ c.Index)) : nest (group i) = i := by
    rcases i with x|(y|z) <;> rfl
  refine .pullback group (fun i j eq => (back i).symm.trans ((congrArg nest eq).trans (back j))) ?_
  rintro (x|(y|z)) <;> rfl

theorem Flow.unassoc : Flow (pair a (pair b c)) n (pair (pair a b) c) n := by
  have back (i : (a.Index ⊕ b.Index) ⊕ c.Index) : group (nest i) = i := by
    rcases i with (x|y)|z <;> rfl
  refine .pullback nest (fun i j eq => (back i).symm.trans ((congrArg group eq).trans (back j))) ?_
  rintro ((x|y)|z) <;> rfl

theorem Flow.swap : Flow (pair a b) n (pair b a) n := by
  refine .pullback (Sum.elim Sum.inr Sum.inl) ?_ ?_
  · rintro (i|i) (j|j) eq <;> cases eq <;> rfl
  · rintro (i|i) <;> rfl

theorem Flow.pad : Flow a n (pair a empty) n := by
  apply Flow.reindex (s := a) (t := pair a empty) (fun i j => j = Sum.inl i) (fun _ _ _ p q => p.trans q.symm)
  rintro (i|i) y got
  · exact ⟨i,y,got,rfl,.same _ _⟩
  · contradiction

theorem Flow.unpad : Flow (pair a empty) n a n :=
  .pullback Sum.inl (fun _ _ => Sum.inl.inj) (fun _ => rfl)

/-- Extend the index space for a callee's freshly named local slots. -/
theorem Flow.extend (order : n ≤ m)
    (old : t.Index → s.Index) (linear : ∀ i j, old i = old j → i = j)
    (fresh : t.Index → Resident → Prop)
    (unique : ∀ i j x y, fresh i x → fresh j y → x.name = y.name → i = j)
    (new : ∀ i x, fresh i x → Fresh n m x)
    (source : ∀ j y, t.get j = some y → (∃ x, s.get (old j) = some x ∧ x.since y) ∨ fresh j y) :
    Flow s n t m := by
  refine ⟨order,?_,?_⟩
  · intro names i j x y before after eq
    have apart {u v x} {i j} (held : s.get (old i) = some u) (rel : u.since v) (born : fresh j x) :
        v.name ≠ x.name := by
      have low := names.bound u ⟨_,held⟩
      have high := (new _ _ born).lower
      have same : u.name = v.name := rel.name
      omega
    rcases source _ _ before with ⟨u,hs,prev⟩|issued <;>
      rcases source _ _ after with ⟨v,ht,next⟩|created
    · exact linear _ _ (names.unique _ _ _ _ hs ht (prev.name.trans (eq.trans next.name.symm)))
    · exact (apart hs prev created eq).elim
    · exact (apart ht next issued eq.symm).elim
    · exact unique _ _ _ _ issued created eq
  · rintro y ⟨j,found⟩
    rcases source j y found with ⟨x,at_,before⟩|issued
    · exact .inl ⟨_,⟨old j,at_⟩,before⟩
    · exact .inr (new _ _ issued)

end Table

end Vive.Core.Reference.BankLifetime
