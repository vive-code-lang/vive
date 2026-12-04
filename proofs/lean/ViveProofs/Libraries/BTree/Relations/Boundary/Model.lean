-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Extrema
import ViveProofs.Libraries.BTree.Relations.Cost

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Boundary

def first (t : Trees) (subset : Bool) (tag : UInt64) := t.tieRank (Extrema.pos t.a (!subset)) 0 tag
def last (t : Trees) (subset : Bool) (tag : UInt64) :=
  if subset then t.tieRank (t.a.n-1) (t.b.n-1) tag else t.flip.tieRank (t.b.n-1) 0 tag

/-- Try the extremes in source order. Only an unresolved result
    goes on to allocate a traversal stack. -/
def verdict (want : Bool) (lo hi : UInt64) : Option Bool :=
  if want then if lo = 0 then some false else if hi = 2 then some false else none
  else if lo = 0 then some true else if lo = 1 then some false
    else if hi = 0 then some true else if hi = 1 then some false else none

def encode (b : Option Bool) := (b.map number).getD 2

def cut (t : Trees) (want : Bool) (result : Option Bool) := ∃ lo hi, first t want lo ∧ last t want hi ∧ result = verdict want lo hi

variable {t : Trees}

theorem before (lt : t.tieRank (t.a.n-1) 0 0) (l : 0 < t.a.n) : t.holds false 0 0 := by
  intro i _ live
  simp only [Bool.false_eq_true,iff_false]
  rintro ⟨j,lo,inside,tie⟩
  unfold Trees.leftIn at live
  exact Trees.apart lt (by unfold Trees.leftIn;omega) inside (by omega) lo tie

theorem touches (hit : t.tieRank (t.a.n-1) 0 1) (l : 0 < t.a.n) (r : 0 < t.b.n) : ¬t.holds false 0 0 := by
  intro h
  have active : t.leftIn (t.a.n-1) := by unfold Trees.leftIn;omega
  exact Bool.noConfusion ((h _ (Nat.zero_le _) active).mp ⟨0,Nat.le_refl _,r,Trees.equal_ hit⟩)

theorem outsideL (lt : t.tieRank 0 0 0) (l : 0 < t.a.n) : ¬ t.holds true 0 0 := by
  intro h
  obtain ⟨j,lo,inside,tie⟩ := (h 0 (Nat.le_refl _) l).mpr rfl
  exact Trees.apart lt l inside (Nat.le_refl _) lo tie

theorem outsideR (gt : t.tieRank (t.a.n-1) (t.b.n-1) 2) (l : 0 < t.a.n) (r : 0 < t.b.n) : ¬ t.holds true 0 0 := by
  intro h
  have active : t.leftIn (t.a.n-1) := by unfold Trees.leftIn;omega
  obtain ⟨j,_,inside,tie⟩ := (h _ (Nat.zero_le _) active).mpr rfl
  unfold Trees.rightIn at inside
  exact Trees.beyond gt (by unfold Trees.rightIn;omega) active (by omega) (Nat.le_refl _) tie

theorem pick (c : cut t w x) (l : 0 < t.a.n) (r : 0 < t.b.n) : decided (t.holds w 0 0) x := by
  obtain ⟨lo,hi,a,b,rfl⟩ := c
  cases w
  · simp only [verdict,Bool.false_eq_true,↓reduceIte]
    split
    · subst lo
      exact decided_some (by simp [answer,before a l])
    split
    · subst lo
      exact decided_some (by simp [answer,touches a l r])
    split
    · subst hi
      have holds := Trees.disjoint.mpr (before (t:=t.flip) b r)
      exact decided_some (by simp [answer,holds])
    split
    · subst hi
      have no : ¬ t.holds false 0 0 := fun h => touches (t:=t.flip) b r l (Trees.symmetric h)
      exact decided_some (by simp [answer,no])
    exact decided_none
  · simp only [verdict,↓reduceIte]
    split
    · subst lo
      exact decided_some (by simp [answer,outsideL a l])
    split
    · subst hi
      exact decided_some (by simp [answer,outsideR b l r])
    exact decided_none

end Boundary

end Relations

end ViveProofs.Libraries.BTree
