-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Order

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- The pending runs cover contiguous source positions. The partially
    written output has distinct indices in their combined range. -/
def In (first stop k : Nat) := first ≤ k ∧ k < stop

structure Segment (ord : Order Nat) (src : IndexMap) (first stop low high : Nat) : Prop where
  from_ : ∀ i, In first stop i → In low high (src i)
  distinct : ∀ i j, In first stop i → In first stop j → src i = src j → i = j
  sorted : ∀ i j, first ≤ i → i ≤ j → j < stop → ord.le (src i) (src j)

abbrev Run (ord : Order Nat) (src : IndexMap) (first stop : Nat) := Segment ord src first stop first stop

namespace Run

theorem full (h : Run ord src 0 n) : Plan n src ∧ Sorted ord src n :=
  ⟨⟨fun i lt => (h.from_ i ⟨Nat.zero_le _,lt⟩).2,
    fun i j a b => h.distinct i j ⟨Nat.zero_le _,a⟩ ⟨Nat.zero_le _,b⟩⟩,fun i j => h.sorted i j (Nat.zero_le _)⟩

theorem singleton (eq : src i = i) : Run ord src i (i+1) := by
  refine ⟨?_,?_,?_⟩
  · intro j h
    have same : j = i := by unfold In at h; omega
    simpa [same,eq] using h
  · intro x y a b _
    unfold In at a b
    omega
  · intro x y a b c
    rw [show x = y by omega]
    exact ord.refl _

end Run

theorem Segment.empty : Segment ord src i i low high :=
  ⟨by intro j lt; unfold In at lt; omega,by intro x _ lt; unfold In at lt; omega,by intros; omega⟩

theorem Segment.congr (seg : Segment ord src first stop low high) (agree : ∀ i, In first stop i → dst i = src i) :
    Segment ord dst first stop low high := by
  refine ⟨?_,?_,?_⟩
  · intro i h; rw [agree i h]; exact seg.from_ i h
  · intro i j a b; rw [agree i a,agree j b]; exact seg.distinct i j a b
  · intro i j a b c; rw [agree i ⟨a,by omega⟩,agree j ⟨by omega,c⟩]; exact seg.sorted i j a b c

/-- A proper predecessor in the merged output. -/
def Earlier (ord : Order Nat) (x y : Nat) := ord.le x y ∧ x ≠ y

theorem Segment.emit (seg : Segment ord dst first k low high) (inside : In low high (dst k))
    (prev : ∀ i, In first k i → Earlier ord (dst i) (dst k)) : Segment ord dst first (k+1) low high := by
  refine ⟨?_,?_,?_⟩
  · intro i hit
    by_cases eq : i = k
    · subst i; exact inside
    · exact seg.from_ i (by unfold In at *; omega)
  · intro i j a b e
    by_cases x : i = k <;> by_cases y : j = k
    · omega
    · subst i; exact ((prev j (by unfold In at *; omega)).2 e.symm).elim
    · subst j; exact ((prev i (by unfold In at *; omega)).2 e).elim
    · exact seg.distinct i j (by unfold In at *; omega) (by unfold In at *; omega) e
  · intro i j a b c
    by_cases last : j = k
    · subst j
      by_cases same : i = k
      · subst i; exact ord.refl _
      · exact (prev i ⟨a,by omega⟩).1
    · exact seg.sorted i j a b (by omega)

structure Pair (ord : Order Nat) (src : IndexMap) (first mid stop : Nat) : Prop where
  lo : first ≤ mid
  hi : mid ≤ stop
  left : Run ord src first mid
  right : Run ord src mid stop

namespace Pair

theorem from_ (pair : Pair ord src first mid stop) (h : In first stop i) : In first stop (src i) := by
  have := pair.lo
  have := pair.hi
  by_cases low : i < mid
  · have := pair.left.from_ i ⟨h.1,low⟩
    unfold In at *; omega
  · have := pair.right.from_ i ⟨by omega,h.2⟩
    unfold In at *; omega

theorem distinct (pair : Pair ord src first mid stop) (x : In first stop i) (y : In first stop j)
    (lt : i ≠ j) : src i ≠ src j := by
  intro e
  by_cases a : i < mid <;> by_cases b : j < mid
  · exact lt (pair.left.distinct _ _ ⟨x.1,a⟩ ⟨y.1,b⟩ e)
  · have := pair.left.from_ _ ⟨x.1,a⟩
    have := pair.right.from_ _ ⟨by omega,y.2⟩
    unfold In at *; omega
  · have := pair.right.from_ _ ⟨by omega,x.2⟩
    have := pair.left.from_ _ ⟨y.1,b⟩
    unfold In at *; omega
  · exact lt (pair.right.distinct _ _ ⟨by omega,x.2⟩ ⟨by omega,y.2⟩ e)

theorem tie_left (pair : Pair (original ord data) src first mid stop)
    (a : In first mid i) (b : In mid stop j) (cmp : ord.le (data (src i)) (data (src j))) :
    (original ord data).le (src i) (src j) :=
  ⟨cmp,fun _ => Nat.le_trans (Nat.le_of_lt (pair.left.from_ i a).2) (pair.right.from_ j b).1⟩

end Pair

end ViveProofs.Libraries.Resident.Stable
