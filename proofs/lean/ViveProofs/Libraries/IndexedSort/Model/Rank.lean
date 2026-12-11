-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core

/-- A three-way order has codes for less, equal and greater. Both
    non-strict inequalities hold in the equal case. -/
structure Three (o : Order α) (x y : α) (r : UInt64) : Prop where
  valid : r = 0 ∨ r = 1 ∨ r = 2
  left : r ≠ 2 → o.le x y
  right : r ≠ 0 → o.le y x

theorem Three.lower (cmp : Three o x y r) (lt : r = 0) : o.le x y := cmp.left (by rw [lt]; decide)

theorem Three.upper (cmp : Three o x y r) (gt : r = 2) : o.le y x := cmp.right (by rw [gt]; decide)

theorem Three.equal (cmp : Three o x y r) (eq : r = 1) : o.le x y ∧ o.le y x :=
  ⟨cmp.left (by rw [eq]; decide),cmp.right (by rw [eq]; decide)⟩

/-- A structural key comparator gives an exact three-way code.
    Records may compare equal while non-key fields differ. -/
structure Rank (o : Order α) (x y : α) (r : UInt64) : Prop where
  values : r = 0 ∨ r = 1 ∨ r = 2
  left : r ≠ 2 ↔ o.le x y
  right : r ≠ 0 ↔ o.le y x

theorem Rank.three (h : Rank o x y r) : Three o x y r := ⟨h.values,h.left.mp,h.right.mp⟩

def Order.on (o : Order α) (f : β → α) : Order β where
  le x y := o.le (f x) (f y)
  refl _ := o.refl _
  trans := o.trans

def Order.integers : Order Int := ⟨(· ≤ ·),Int.le_refl,Int.le_trans⟩

def Order.tie : Order α := ⟨fun _ _ => True,fun _ => True.intro,fun _ _ => True.intro⟩

/-- Lexicographic composition. The second key matters exactly when the
    first keys compare equally in both directions. -/
def Order.join (a b : Order α) : Order α where
  le x y := a.le x y ∧ (a.le y x → b.le x y)
  refl x := ⟨a.refl x,fun _ => b.refl x⟩
  trans h k :=
    ⟨a.trans h.1 k.1,fun backward => b.trans (h.2 (a.trans k.1 backward)) (k.2 (a.trans backward h.1))⟩

theorem Rank.tie (x y : α) : Rank .tie x y 1 := ⟨.inr (.inl rfl),by simp [Order.tie],by simp [Order.tie]⟩

theorem Rank.on {f : β → α} (h : Rank ord (f x) (f y) r) : Rank (ord.on f) x y r :=
  ⟨h.values,h.left,h.right⟩

theorem Rank.skip (h : Rank a x y r) (diff : r ≠ 1) : Rank (a.join b) x y r := by
  have left := h.left
  have right := h.right
  rcases h.values with eq|eq|eq <;> subst r <;> simp_all [Order.join]
  all_goals constructor <;> simp_all

theorem Rank.next (h : Rank a x y 1) (k : Rank b x y r) : Rank (a.join b) x y r := by
  have left := h.left.mp (by decide)
  have right := h.right.mp (by decide)
  exact ⟨k.values,by simpa [Order.join,left,right] using k.left,by simpa [Order.join,left,right] using k.right⟩

def Words.rank (x y : UInt64) := IR.Bin.order.eval x y

theorem Rank.integerKeys (fst snd : UInt64) (preserves : fst ≤ snd ↔ o.le x y)
    (backward : snd ≤ fst ↔ o.le y x) : Rank o x y (Words.rank fst snd) := by
  by_cases lt : fst < snd
  · rw [show Words.rank fst snd = 0 by simp [Words.rank,IR.Bin.eval,lt]]
    refine ⟨.inl rfl,?_,?_⟩ <;> simp only [←preserves,←backward,UInt64.le_iff_toNat_le]
    all_goals have order := UInt64.lt_iff_toNat_lt.mp lt; simp <;> omega
  by_cases eq : fst = snd
  · rw [show Words.rank fst snd = 1 by simp [Words.rank,IR.Bin.eval,eq]]
    exact ⟨.inr (.inl rfl),by simp [←preserves,eq],by simp [←backward,eq]⟩
  rw [show Words.rank fst snd = 2 by simp [Words.rank,IR.Bin.eval,lt,eq]]
  rw [UInt64.lt_iff_toNat_lt] at lt
  have ne : fst.toNat ≠ snd.toNat := fun same => eq (UInt64.toNat_inj.mp same)
  refine ⟨.inr (.inr rfl),?_,?_⟩ <;> simp only [←preserves,←backward,UInt64.le_iff_toNat_le]
  all_goals simp <;> omega

end ViveProofs.Libraries.IndexedSort
