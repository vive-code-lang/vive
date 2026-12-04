-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Meaning

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

def suffix (v : Arena) (i : Nat) : Keys := fun x => ∃ k, i ≤ k ∧ k < v.n ∧ tie v.order (v.key k) x

def combines (t : Trees) (k : Kind) (i j : Nat) := k.select (suffix t.a i) (suffix t.b j)
def seeking (t : Trees) (w : Bool) (i : Nat) := filter w (suffix t.a i) (suffix t.b 0)

variable {v : Arena} {t : Trees} {k : Kind}

theorem emptySuffix (over : v.n ≤ i) : suffix v i = nil := empty (by rintro _ ⟨j,le,in_,_⟩; omega)
theorem closedSuffix (v : Arena) (i : Nat) : closed v.order (suffix v i) := by
  rintro _ _ eq ⟨j,lo,hi,h⟩
  exact ⟨j,lo,hi,tie_trans h eq⟩

theorem firstKey (lt : i < v.n) : Visit v.order (v.key i) true (suffix v i) (suffix v (i+1)) := by
  constructor
  · intro x
    constructor
    · rintro ⟨j,lo,hi,eq⟩
      by_cases first : j=i
      · subst j;exact .inl ⟨rfl,eq⟩
      · exact .inr ⟨j,by omega,hi,eq⟩
    · rintro (hit|⟨j,lo,hi,eq⟩)
      · exact ⟨i,Nat.le_refl _,lt,hit.2⟩
      · exact ⟨j,by omega,hi,eq⟩
  · rintro _ ⟨j,lo,hi,eq⟩
    exact transR (v.ordered _ _ lo hi) eq.1

theorem fromLeft (lt : t.tieRank i j 0) : before t.a.order (t.a.key i) (t.b.key j) :=
  ⟨lt.left.mp (by decide),fun h => lt.right.mpr h rfl⟩

theorem fromRight (gt : t.tieRank i j 2) : before t.a.order (t.b.key j) (t.a.key i) :=
  ⟨gt.right.mp (by decide),fun h => gt.left.mpr h rfl⟩

theorem forward (lt : before v.order x (v.key j)) : later v.order x (suffix v j) := by
  rintro _ ⟨i,lo,hi,eq⟩
  exact transR (transR lt (v.sorted lo hi)) eq.1

theorem lastOnly (hit : j < v.n) : suffix v j (v.key j) := ⟨j,Nat.le_refl _,hit,tie_refl _ _⟩

theorem firstRight (h : j < t.b.n) : Visit t.a.order (t.b.key j) true (suffix t.b j) (suffix t.b (j+1)) := by
  rw [Trees.same]; exact firstKey h

theorem less (lt : i < t.a.n) (cmp : t.tieRank i j 0 ∨ t.b.n ≤ j) :
    Visit t.a.order (t.a.key i) (k.admit true false) (combines t k i j) (combines t k (i+1) j) := by
  refine Visit.combine k (firstKey lt) (Visit.absent ?_)
  rcases cmp with cmp|done_
  · rw [Trees.same]; apply forward
    rw [←Trees.same]; exact fromLeft cmp
  · rw [emptySuffix done_];exact fun _ h => h.elim

theorem more (lt : j < t.b.n) (cmp : t.tieRank i j 2 ∨ t.a.n ≤ i) :
    Visit t.a.order (t.b.key j) (k.admit false true) (combines t k i j) (combines t k i (j+1)) := by
  refine Visit.combine k (Visit.absent ?_) (firstRight lt)
  rcases cmp with cmp|done_
  · exact forward (fromRight cmp)
  · rw [emptySuffix done_];exact fun _ h => h.elim

theorem both (l : i < t.a.n) (r : j < t.b.n) (cmp : t.tieRank i j 1) :
    Visit t.a.order (t.a.key i) (k.admit true true) (combines t k i j) (combines t k (i+1) (j+1)) :=
  Visit.combine k (firstKey l) ((firstRight r).rekey (Trees.equal_ cmp))

theorem appears : suffix t.b j (t.a.key i) ↔ t.appears i j := by
  unfold suffix Trees.appears
  exact ⟨fun ⟨k,lo,hi,eq⟩ => ⟨k,lo,hi,Trees.flip_tied.mp eq⟩,
    fun ⟨k,lo,hi,eq⟩ => ⟨k,lo,hi,Trees.flip_tied.mpr eq⟩⟩

theorem lookup (lt : i < t.a.n) (hit : b = true ↔ t.appears i 0) (w : Bool) :
    Visit t.a.order (t.a.key i) (b == w) (seeking t w i) (seeking t w (i+1)) := by
  have closed_ : closed t.a.order (suffix t.b 0) := by rw [Trees.same];exact closedSuffix _ _
  exact Visit.select (firstKey lt) closed_ (appears.trans hit.symm) w

theorem endLeft (no : k.admit false true = false) (left : t.a.n ≤ i) : combines t k i j = nil := by
  unfold combines
  rw [emptySuffix left]
  cases k <;> simp [Kind.admit] at no <;> exact empty (by simp [Kind.select,Kind.test,nil])
theorem endRight (no : k.admit true false = false) (right : t.b.n ≤ j) : combines t k i j = nil := by
  unfold combines
  rw [emptySuffix right]
  cases k <;> simp [Kind.admit] at no <;> exact empty (by simp [Kind.select,Kind.test,nil])
theorem endBoth (a : t.a.n ≤ i) (b : t.b.n ≤ j) : combines t k i j = nil := by
  unfold combines
  rw [emptySuffix a,emptySuffix b]
  exact empty (fun _ h => (Kind.some_ h).elim id id)
theorem endSeek (done_ : t.a.n ≤ i) : seeking t w i = nil := by
  unfold seeking
  rw [emptySuffix done_];exact empty (fun _ h => h.1)

end Algebra

end ViveProofs.Libraries.BTree
