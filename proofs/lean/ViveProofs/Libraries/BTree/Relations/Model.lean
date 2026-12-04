-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

/-- Two sparse maps with the same declared structural key order. -/
structure Trees where
  a : Arena
  b : Arena
  depthA : Nat
  depthB : Nat
  left : Shape a depthA
  right : Shape b depthB
  order : a.projection = b.projection

theorem checked (h : Shape v z) : Valid v := by
  rcases h with ⟨a,b,c,_⟩|t
  · exact .inl ⟨a,b,c⟩
  · exact .inr ⟨_,t⟩

namespace Trees

def flip (t : Trees) : Trees := ⟨t.b,t.a,t.depthB,t.depthA,t.right,t.left,t.order.symm⟩
abbrev le (t : Trees) := t.a.order.le
abbrev tied (t : Trees) (i j : Nat) := t.a.Tied (t.b.key j) i
abbrev tieRank (t : Trees) (i j : Nat) := Rank t.a.order (t.a.key i) (t.b.key j)
abbrev leftIn (t : Trees) (i : Nat) := i < t.a.n
abbrev rightIn (t : Trees) (j : Nat) := j < t.b.n

variable {t : Trees}
theorem same : t.a.order = t.b.order := congrArg StructuralKeys.Plan.order t.order
theorem sortedR (le : i ≤ j) (h : t.rightIn j) : t.le (t.b.key i) (t.b.key j) := by
  unfold Trees.le
  rw [same]
  exact t.b.sorted le h

theorem flip_tied : t.flip.tied j i ↔ t.tied i j := by
  unfold tied Store.Tied flip
  rw [same]
  exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

theorem increasing (ij : t.tied i j) (lr : t.tied l r) (lt : i < l)
    (left : t.leftIn l) (right : t.rightIn j) : j < r := by
  by_cases less : j < r
  · exact less
  have ordered := t.a.ordered i l lt left
  exact (ordered.2 (t.a.order.trans lr.1 (t.a.order.trans (sortedR (i:=r) (by omega) right) ij.2))).elim

theorem single (ij : t.tied i j) (ir : t.tied i r) (j_ : t.rightIn j) (r_ : t.rightIn r) : j = r :=
  t.b.tied_unique j_ r_ (flip_tied.mpr ij) (flip_tied.mpr ir)

theorem equal_ (h : t.tieRank i j 1) : t.tied i j := ⟨h.left.mp (by decide),h.right.mp (by decide)⟩

/-- No rank at or below i can tie a rank at or above j across a strict separating cut. -/
theorem apart (h : t.tieRank i j 0) (i_ : t.leftIn i) (v : t.rightIn y) (small : x ≤ i) (large : j ≤ y) : ¬t.tied x y := by
  intro match_
  have r := t.a.order.trans (sortedR large v) (t.a.order.trans match_.2 (t.a.sorted small i_))
  exact h.right.mpr r rfl

theorem beyond (h : t.tieRank i j 2) (j_ : t.rightIn j) (v : t.leftIn x) (small : y ≤ j) (large : i ≤ x) : ¬t.tied x y := by
  intro match_
  exact h.left.mpr (t.a.order.trans (t.a.sorted large v) (t.a.order.trans match_.1 (sortedR small j_))) rfl

/-- Presence of a left key in the right suffix. -/
def appears (t : Trees) (i j : Nat) := ∃ k, j ≤ k ∧ t.rightIn k ∧ t.tied i k

/-- Every left key in the suffix belongs to the right suffix (subset)
    or lies outside it (disjointness). The decision uses order equality. -/
def holds (t : Trees) (want : Bool) (i j : Nat) := ∀ l, i ≤ l → t.leftIn l → (t.appears l j ↔ want = true)

theorem empty (done_ : t.a.n ≤ i) : t.holds w i j := by intro l lower inside; unfold leftIn at inside; omega
theorem none (r : t.b.n ≤ j) : ¬ t.appears i j := by rintro ⟨k,le,h,_⟩; unfold rightIn at h; omega

theorem cons (l : t.leftIn i) :
    t.holds w i j ↔ (t.appears i j ↔ w = true) ∧ t.holds w (i+1) j := by
  constructor
  · intro h
    exact ⟨h i (Nat.le_refl _) l,fun k hk => h k (by omega)⟩
  · intro h k lower live
    by_cases eq : i = k
    · subst k; exact h.1
    exact h.2 k (by omega) live

theorem noRight (l : t.leftIn i) (r : t.b.n ≤ j) : t.holds w i j ↔ w = false := by
  cases w with
  | true => simp [cons l,none r]
  | false =>
    constructor
    · intro _; rfl
    · intro _ k _ _; simp [none r]

theorem less (h : t.tieRank i j 0) (l : t.leftIn i) :
    t.holds w i j ↔ w = false ∧ t.holds w (i+1) j := by
  have no : ¬t.appears i j := by
    rintro ⟨k,lower,live,hit⟩
    exact apart h l live (Nat.le_refl _) lower hit
  cases w <;> simp [cons l,no]

theorem skip (no : ∀ k, i ≤ k → t.leftIn k → ¬ t.tied k j) :
    t.holds w i j ↔ t.holds w i (j+1) := by
  have eq (k) (lower : i ≤ k) (live : t.leftIn k) : t.appears k j ↔ t.appears k (j+1) := by
    constructor
    · rintro ⟨r,le,mem,tie⟩
      have ne : j ≠ r := fun h => no k lower live (h ▸ tie)
      exact ⟨r,by omega,mem,tie⟩
    · rintro ⟨r,le,mem,tie⟩; exact ⟨r,by omega,mem,tie⟩
  exact ⟨fun h k lower live => (eq k lower live).symm.trans (h k lower live),
    fun h k lower live => (eq k lower live).trans (h k lower live)⟩

theorem greater (h : t.tieRank i j 2) (r : t.rightIn j) :
    t.holds w i j ↔ t.holds w i (j+1) :=
  skip fun _ lower live => beyond h r live (Nat.le_refl _) lower

theorem both (hit : t.tied i j) (l : t.leftIn i) (r : t.rightIn j) :
    t.holds w i j ↔ w = true ∧ t.holds w (i+1) (j+1) := by
  have found : t.appears i j := ⟨j,Nat.le_refl _,r,hit⟩
  have same : t.holds w (i+1) j ↔ t.holds w (i+1) (j+1) :=
    skip (fun _ lower live h => Nat.lt_irrefl _ (increasing hit h lower live r))
  rw [cons l,same]
  simp [found]

theorem cardinality (t : Trees) (i j : Nat) (holds : t.holds true i j) :
    t.a.n - i ≤ t.b.n - j := by
  by_cases active : i < t.a.n
  · obtain ⟨k,le,inside,hit⟩ := (holds i (Nat.le_refl _) active).mpr rfl
    have tail_ : t.holds true (i+1) (k+1) := by
      intro l lower live
      obtain ⟨r,_,mem,h⟩ := (holds l (by omega) live).mpr rfl
      exact ⟨fun _ => rfl,fun _ => ⟨r,increasing hit h lower live inside,mem,h⟩⟩
    have rest := cardinality t (i+1) (k+1) tail_
    unfold rightIn at inside
    omega
  · omega
termination_by t.a.n - i

theorem symmetric (h : t.holds false i j) : t.flip.holds false j i := by
  intro l lb li
  simp only [Bool.false_eq_true,iff_false]
  rintro ⟨r,rb,ri,eq⟩
  have bad := (h r rb ri).mp ⟨l,lb,li,flip_tied.mp eq⟩
  contradiction

theorem disjoint : t.holds false i j ↔ t.flip.holds false j i := ⟨symmetric,fun h => symmetric h⟩

end Trees

end Relations

end ViveProofs.Libraries.BTree
