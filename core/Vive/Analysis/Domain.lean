-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! A finite-height inference domain. A successful merge is the least
    upper bound; a conflict excludes every possible common upper bound.
    Arrays carry the pointwise order and the sum of their cells’ ranks. -/

namespace Vive.Analysis

inductive Merge {α : Type} (rel : α → α → Prop) (a b : α) : Type where
  | ok (c : α) (left : rel a c) (right : rel b c)
      (least : ∀ u, rel a u → rel b u → rel c u)
  | conflict (no : ∀ u, rel a u → rel b u → False)

structure Domain (α : Type) where
  le : α → α → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  rank : α → Nat
  growth : ∀ {x y}, le x y → x = y ∨ rank y < rank x
  merge : ∀ x y, Merge le x y

namespace Domain

theorem antisymm (d : Domain α) (h : d.le a b) (k : d.le b a) : a = b := by
  rcases d.growth h with eq | decrease
  · exact eq
  rcases d.growth k with eq | decrease'
  · exact eq.symm
  omega

variable {α : Type} (d : Nat → Domain α)

def Cells : Nat → List α → List α → Prop
  | _, [], [] => True
  | i, a :: as, b :: bs => (d i).le a b ∧ Cells (i+1) as bs
  | _, _, _ => False

private theorem cells_refl : ∀ i as, Cells d i as as
  | _, [] => True.intro
  | i, a :: as => ⟨(d i).refl a,cells_refl (i+1) as⟩

private theorem cells_trans (h : Cells d i as bs) (k : Cells d i bs cs) : Cells d i as cs := by
  induction as generalizing i bs cs <;> cases bs <;> cases cs <;> try contradiction
  · trivial
  · rename_i a as ih b bs c cs
    exact ⟨(d i).trans h.1 k.1,ih h.2 k.2⟩

def weight : Nat → List α → Nat
  | _, [] => 0
  | i, a :: as => (d i).rank a + weight (i+1) as

private theorem grows (h : Cells d i as bs) : as = bs ∨ weight d i bs < weight d i as := by
  induction as generalizing i bs <;> cases bs <;> try contradiction
  · exact .inl rfl
  · rename_i a as ih b bs
    rcases (d i).growth h.1 with rfl | one <;> rcases ih h.2 with rfl | many
    · exact .inl rfl
    all_goals right; simp only [weight]; omega

private theorem cells_iff : Cells d i as bs ↔ as.length = bs.length ∧
    ∀ j x y, as[j]? = some x → bs[j]? = some y → (d (i+j)).le x y := by
  induction as generalizing i bs <;> cases bs <;> try simp [Cells]
  rename_i a as ih b bs
  rw [ih]
  constructor
  · rintro ⟨one,len,rest⟩
    refine ⟨len,?_⟩
    rintro (_|j) x y hx hy
    · simpa [← Option.some.inj hx,← Option.some.inj hy] using one
    · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rest j x y hx hy
  · rintro ⟨len,atIndex⟩
    refine ⟨atIndex 0 a b rfl rfl,len,?_⟩
    intro j x y hx hy
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using atIndex (j+1) x y hx hy

private theorem rows_iff {a b : Array α} : Cells d 0 a.toList b.toList ↔ a.size = b.size ∧
    ∀ i (x : i < a.size) (y : i < b.size), (d i).le a[i] b[i] := by
  simp only [cells_iff,Array.length_toList,Nat.zero_add,Array.getElem?_toList,
    Array.getElem?_eq_some_iff]
  constructor
  · exact fun ⟨len,all⟩ => ⟨len,fun i x y => all i _ _ ⟨x,rfl⟩ ⟨y,rfl⟩⟩
  · rintro ⟨len,all⟩
    exact ⟨len,by rintro i _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact all i x y⟩

private def Least (cell : Domain α) (x y z : α) :=
  cell.le x z ∧ cell.le y z ∧ ∀ u, cell.le x u → cell.le y u → cell.le z u

/-- Accumulate the least upper bounds in slot order. The prefix proof keeps
    both inputs in bounds and the output array can grow without list copies. -/
@[specialize] private def mergeCells (a b : Array α) (length : a.size = b.size)
    (out : Array α) (width : out.size ≤ a.size)
    (done : ∀ i (h : i < out.size), Least (d i) a[i] b[i] out[i]) :
    Merge (fun x y : Array α => Cells d 0 x.toList y.toList) a b :=
  let i := out.size
  if h : i < a.size then
    match (d i).merge a[i] b[i] with
    | .conflict bad => .conflict (by
        intro u l r
        obtain ⟨w,left⟩ := (rows_iff d).mp l
        obtain ⟨_,right⟩ := (rows_iff d).mp r
        exact bad u[i] (left i h (by omega)) (right i (by omega) (by omega)))
    | .ok x l r best =>
      mergeCells a b length (out.push x) (by simp; omega) (by
        intro j hj
        by_cases eq : j = i
        · subst j
          simp only [i,Array.getElem_push_eq]
          exact ⟨l,r,best⟩
        · have pos : j < out.size := by simp at hj; omega
          rw [Array.getElem_push_lt pos]
          exact done j pos)
  else
    .ok out ((rows_iff d).mpr ⟨by omega,fun j _ hj => (done j hj).1⟩)
      ((rows_iff d).mpr ⟨by omega,fun j _ hj => (done j hj).2.1⟩) (by
        intro u l r
        obtain ⟨w,left⟩ := (rows_iff d).mp l
        obtain ⟨_,right⟩ := (rows_iff d).mp r
        exact (rows_iff d).mpr ⟨by omega,fun j hj hu =>
          (done j hj).2.2 _ (left j (by omega) hu) (right j (by omega) hu)⟩)
termination_by a.size - out.size

@[inline] def arrays : Domain (Array α) where
  le a b := Cells d 0 a.toList b.toList
  refl _ := cells_refl ..
  trans := cells_trans d
  rank a := weight d 0 a.toList
  growth h := (grows d h).imp_left Array.toList_inj.mp
  merge a b :=
    if eq : a.size = b.size then
      mergeCells d a b eq (Array.emptyWithCapacity a.size) (by simp) (by simp)
    else .conflict fun _ l r => eq (((rows_iff d).mp l).1.trans ((rows_iff d).mp r).1.symm)

theorem arrays_iff : (arrays d).le a b ↔ a.size = b.size ∧
    ∀ i x y, a[i]? = some x → b[i]? = some y → (d i).le x y := by
  simp only [arrays,cells_iff,Array.length_toList,Array.getElem?_toList,Nat.zero_add]

theorem weight_bound (hb : ∀ i x, (d i).rank x ≤ n) (i : Nat) (xs : List α) :
    weight d i xs ≤ xs.length * n := by
  induction xs generalizing i
  · simp [weight]
  · rename_i x xs ih
    simpa [weight,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (hb i x) (ih (i+1))

end Domain
end Vive.Analysis
