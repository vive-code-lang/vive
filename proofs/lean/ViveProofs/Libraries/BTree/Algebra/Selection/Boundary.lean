-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Progress

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Selection

/-- Left suffix with its final key excluded. -/
def trimmed (v : Arena) (i : Nat) : Keys := fun x => ∃ k, i ≤ k ∧ k+1 < v.n ∧ tie v.order (v.key k) x

theorem trimmed_nil {v : Arena} (absent : v.n ≤ i+1) : trimmed v i = nil := empty (by rintro _ ⟨_,lo,hi,_⟩;omega)

theorem first_trimmed {v : Arena} (lt : i+1 < v.n) : Visit v.order (v.key i) true (trimmed v i) (trimmed v (i+1)) := by
  refine ⟨fun x => ?_,?_⟩
  · constructor
    · rintro ⟨k,lo,hi,eq⟩
      by_cases e : i=k
      · subst k;exact .inl ⟨rfl,eq⟩
      · exact .inr ⟨k,by omega,hi,eq⟩
    · rintro (eq|⟨k,lo,hi,eq⟩)
      · exact ⟨i,Nat.le_refl _,lt,eq.2⟩
      · exact ⟨k,by omega,hi,eq⟩
  · rintro _ ⟨k,lo,hi,eq⟩
    exact transR (v.ordered _ _ lo (by omega)) eq.1

variable {t : Trees}

theorem disjoint {z : Value} (h : t.holds false 0 0) (a : suffix t.a 0 z) : ¬ suffix t.b 0 z := by
  obtain ⟨i,lo,live,eq⟩ := a
  rintro ⟨j,low,ok,same⟩
  rw [←Trees.same] at same
  have bad := (h i lo live).mp ⟨j,low,ok,tie_trans eq (tie_symm same)⟩
  contradiction

theorem emptyCommon (h : t.holds false 0 0) : combines t .intersection 0 0 = nil :=
  empty fun _ p => disjoint h p.1 p.2
theorem allDifference (h : t.holds false 0 0) : combines t .difference 0 0 = suffix t.a 0 :=
  funext fun _ => propext ⟨And.left,fun a => ⟨a,disjoint h a⟩⟩

/-- Characterize the sole shared rank when one endpoint touches the
    other set. It keeps the complete original left representative. -/
def sole (t : Trees) (edge : Nat) :=
  edge < t.a.n ∧ ∀ i, i < t.a.n → (t.appears i 0 ↔ i = edge)

theorem soleFirst (a : 0<t.a.n) (b : 0<t.b.n) (hit : t.tieRank 0 (t.b.n-1) 1) : sole t 0 := by
  have tie_ := Trees.equal_ hit
  have valid : t.b.n-1 < t.b.n := by omega
  refine ⟨a,fun i live => ⟨?_,?_⟩⟩
  · rintro ⟨j,_,h,tie⟩
    by_cases first : i=0
    · exact first
    have lt := Trees.increasing tie_ tie (by omega) live valid
    unfold Trees.rightIn at h;omega
  · rintro rfl;exact ⟨_,Nat.zero_le _,valid,tie_⟩

theorem soleLast (a : 0<t.a.n) (b : 0<t.b.n) (hit : t.tieRank (t.a.n-1) 0 1) : sole t (t.a.n-1) := by
  have tie_ := Trees.equal_ hit
  have valid : t.a.n-1 < t.a.n := by omega
  refine ⟨valid,fun i live => ⟨?_,?_⟩⟩
  · rintro ⟨j,_,h,tie⟩
    by_cases last : i=t.a.n-1
    · exact last
    have lt := Trees.increasing tie tie_ (by omega) valid h
    omega
  · rintro rfl;exact ⟨0,Nat.zero_le _,b,tie_⟩

theorem soleMatch {edge : Nat} (h : sole t edge) (live : i < t.a.n) (eq : tie t.a.order (t.a.key i) z) : suffix t.b 0 z ↔ i = edge := by
  have same : closed t.a.order (suffix t.b 0) := by rw [Trees.same]; exact closedSuffix _ _
  exact (change same eq).trans (appears.trans (h.2 _ live))

theorem common (h : sole t i) : combines t .intersection 0 0 = tie t.a.order (t.a.key i) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨k,_,live,eq⟩,yes⟩
    rwa [(soleMatch h live eq).mp yes] at eq
  · intro eq
    exact ⟨⟨i,Nat.zero_le _,h.1,eq⟩,(soleMatch h h.1 eq).mpr rfl⟩

theorem dropFirst (h : sole t 0) : combines t .difference 0 0 = suffix t.a 1 := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨i,_,live,eq⟩,no⟩
    have ne : i ≠ 0 := fun e => no ((soleMatch h live eq).mpr e)
    exact ⟨i,by omega,live,eq⟩
  · rintro ⟨i,lo,live,eq⟩
    exact ⟨⟨i,Nat.zero_le _,live,eq⟩,fun yes => by have := (soleMatch h live eq).mp yes;omega⟩

theorem dropLast (h : sole t (t.a.n-1)) : combines t .difference 0 0 = trimmed t.a 0 := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨i,lo,live,eq⟩,no⟩
    have ne : i ≠ t.a.n-1 := fun e => no ((soleMatch h live eq).mpr e)
    exact ⟨i,lo,by omega,eq⟩
  · rintro ⟨i,lo,hi,eq⟩
    have live : i<t.a.n := by omega
    exact ⟨⟨i,lo,live,eq⟩,fun yes => by have := (soleMatch h live eq).mp yes;omega⟩

theorem separated (lt : t.tieRank 0 (t.b.n-1) 2) (b : 0<t.b.n) : t.holds false 0 0 := by
  intro i low live
  simp only [Bool.false_eq_true,iff_false]
  rintro ⟨j,_,bound,tied⟩
  unfold Trees.rightIn at bound
  exact Trees.beyond lt (by unfold Trees.rightIn;omega) live (by omega) low tied


end Selection

end Algebra

end ViveProofs.Libraries.BTree
