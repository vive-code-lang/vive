-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.History

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

def contains (s : Store) (item : Value) := ∃ i, i < s.n ∧ s.pair i = item
def solitary (t : Trees) (i : Nat) := ∀ j, j < t.b.n → ¬t.tied i j

/-- The right pair wins even when two different keys have the same
    declared ordering projection. -/
def members (t : Trees) (i j : Nat) (item : Value) :=
  (∃ r, r < j ∧ t.b.pair r = item) ∨ (∃ l, l < i ∧ solitary t l ∧ t.a.pair l = item)

theorem Dense.member (u : Dense) (ok : u.CanPush k) (val item : Value) :
    contains (u.push k val ok).toStore item ↔ contains u.toStore item ∨ Value.record [k,val] = item := by
  constructor
  · rintro ⟨i,low,eq⟩
    change i < u.n+1 at low
    rw [Dense.pushed] at eq
    split at eq
    · exact .inr eq
    exact .inl ⟨i,by omega,eq⟩
  rintro (⟨i,low,eq⟩|eq)
  · exact ⟨i,show i < u.n+1 by omega,by rw [Dense.pushed,if_neg (by omega),eq]⟩
  exact ⟨u.n,Nat.lt_succ_self _,by rw [Dense.pushed,if_pos rfl,eq]⟩

private theorem left (t : Trees) (x : Value) :
    members t (i+1) j x ↔ members t i j x ∨ solitary t i ∧ t.a.pair i = x := by
  constructor
  · rintro (right|⟨l,low,yes,eq⟩)
    · exact .inl (.inl right)
    by_cases last : l=i
    · subst l; exact .inr ⟨yes,eq⟩
    exact .inl (.inr ⟨l,by omega,yes,eq⟩)
  rintro ((right|⟨l,low,yes,eq⟩)|⟨yes,eq⟩)
  · exact .inl right
  · exact .inr ⟨l,by omega,yes,eq⟩
  · exact .inr ⟨i,by omega,yes,eq⟩

private theorem right (t : Trees) (x : Value) :
    members t i (j+1) x ↔ members t i j x ∨ t.b.pair j = x := by
  constructor
  · rintro (⟨r,low,eq⟩|left)
    · by_cases last : r=j
      · subst r; exact .inr eq
      exact .inl (.inl ⟨r,by omega,eq⟩)
    exact .inl (.inr left)
  rintro ((⟨r,low,eq⟩|left)|eq)
  · exact .inl ⟨r,by omega,eq⟩
  · exact .inr left
  · exact .inl ⟨j,by omega,eq⟩

private theorem extend (h : Progress t i j u) (e : Emit t i j l r k v old)
    (had : ∀ x, contains u.toStore x ↔ members t i j x) (x : Value) :
    members t l r x ↔ members t i j x ∨ Value.record [k,v] = x := by
  cases e with
  | left live before =>
    have only : solitary t i := by
      intro k low tied
      by_cases prior : k < j
      · obtain ⟨r,inside,eq⟩ := (had _).mpr (.inl ⟨k,prior,rfl⟩)
        have key : u.key r = t.b.key k := (List.cons.inj (Value.record.inj eq)).1
        have ahead := (h.later _ inside).left i (by omega) live
        rw [key] at ahead
        exact ahead.2 tied.1
      have e : Emit t i j (i+1) j _ _ none := .left live before
      exact (e.ahead.right k (by omega) low).2 tied.2
    rw [left,show solitary t i = True from propext (iff_true_intro only),true_and]
    rfl
  | right _ _ => exact right t x
  | tied _ b same =>
    have miss : ¬solitary t i := fun h => h _ b same
    rw [left]
    simp only [miss,false_and,or_false]
    exact right t x

theorem History.membership (h : History t dst start i j out m) (item : Value) :
    contains out.toStore item ↔ members t i j item := by
  induction h generalizing item with
  | nil zero _ _ => simp [contains,members,zero]
  | step prior e ok ih =>
    rw [Dense.member,ih item,extend prior.progress e ih]

end ViveProofs.Libraries.BTree.Append
