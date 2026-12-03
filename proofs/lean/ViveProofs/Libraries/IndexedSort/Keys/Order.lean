-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Words

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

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

namespace Keys

/-- Exact key order of a generated reference comparator. -/
def Means (p : Checked) (q : CheckedProc) (sh : ObjectShape) (ord : Order Value) :=
  ∀ policy m x y, Window.Loaded sh x → Window.Loaded sh y → ∃ fuel r,
    Returns p policy fuel (Machine.frame q (pair x y 1)) m true (pair x y r) m ∧ Rank ord x y r

theorem Means.comparator (h : Means p q sh ord) (pol) : Comparator p pol q sh ord := by
  intro x y a b m
  obtain ⟨fuel,r,run_,rank⟩ := h pol m x y a b
  exact ⟨fuel,r,run_,rank.three⟩

theorem meansWord (body : Body q Words.code 2) : Means p q (.scalar .word) Words.order := by
  intro pol m x y a b
  obtain ⟨i,rfl⟩ := Words.loaded a
  obtain ⟨j,rfl⟩ := Words.loaded b
  obtain ⟨fuel,h⟩ := Words.compare (p := p) (pol := pol) (m := m) body i j 1
  exact ⟨fuel,Words.rank i j,h,Rank.integerKeys i j UInt64.le_iff_toNat_le UInt64.le_iff_toNat_le⟩

def value (v : Value) := Objects.Scalar.raw v

def integerOrder (r : IntRep) := Order.integers.on fun x => r.decode (value x)

def Field (x : Value) (i : Nat) : Value :=
  match x with
  | .record fs => fs[i]?.getD default
  | _ => default

/-- Comparisons project the designated fields in declaration order.
    Scalar keys denote mathematical integers. -/
inductive Key where
  | word
  | integer (r : IntRep)
  | unit
  | member (position : Nat) (key tail : Key)
  deriving Repr, DecidableEq

def Key.order : Key → Order Value
  | .word => Words.order
  | .integer r => integerOrder r
  | .unit => .tie
  | .member i k next => (k.order.on (Field · i)).join next.order

end Keys

end ViveProofs.Libraries.IndexedSort
