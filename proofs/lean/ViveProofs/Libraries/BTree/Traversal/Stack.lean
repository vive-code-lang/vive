-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Direction

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

inductive Links (t : Node v a l h) : Nat → Prop where
  | leaf (marker : t.child 0 = 0) (empty : ∀ i, i ≤ t.count → t.left i = t.right i) : Links t 1
  | branch (size : 0 < t.count) (filled : ∀ i, i ≤ t.count → 4 ≤ v.cell (t.child i))
      (kids : ∀ i, i ≤ t.count → Tree v (t.child i) (t.left i) (t.right i) z) : Links t (z+1)

theorem Links.positive (t : Node v a l h) (x : Links t height) : 0 < height := by cases x <;> omega

/-- The first word names the last separator in traversal order. The second
    counts remaining separators on branches and names the current key on leaves. -/
def frameHead (t : Node v a l h) (r : UInt64) :=
  a+9+(if r = 0 then t.count else 1)

def frameKey (t : Node v a l h) (r : UInt64) (i : Nat) :=
  if t.child 0 = 0 then a+10+i else if r = 0 then t.count-1-i else i

theorem frameFits (t : Node v a l h) (r : UInt64) (active : i < t.count) :
    frameHead t r < UInt64.size ∧ frameKey t r i < UInt64.size := by
  have := t.width
  have := t.size
  have := v.words
  unfold frameHead frameKey
  by_cases end_ : r=0 <;> simp only [end_,↓reduceIte] <;> split <;> omega

/-- Each frame covers the rest of one node starting at its next
    separator. The older frames continue exactly at that node's
    outer boundary. Spare space covers all its descendants. -/
inductive Stack (v : Arena) (r : UInt64) (floor cap : Nat) (path : Nat → Nat) : Nat → Nat → Prop where
  | empty (room : floor ≤ cap) : Stack v r floor cap path floor (limit v r)
  | frame (t : Node v a l h) (links : Links t height) (older : Stack v r floor cap path d (rest r l h))
      (space : d+2*height ≤ cap) (node : path d = frameHead t r) (pos : path (d+1) = frameKey t r i) (active : i < t.count) :
      Stack v r floor cap path (d+2) (at_ r (t.rank i))

namespace Stack

variable {v : Arena} {r : UInt64} {floor cap used k : Nat} {path : Nat → Nat} (x : Stack v r floor cap path used k)

include x

theorem index : floor ≤ used ∧ used ≤ cap := by
  induction x with
  | empty h => exact ⟨Nat.le_refl _,h⟩
  | frame t links _ space _ _ _ ih =>
    have := links.positive t
    omega

theorem at_floor : used = floor ↔ k = limit v r := by
  cases x with
  | empty => simp
  | frame t links older _ _ _ active =>
    have := older.index
    have := ahead v r (t.points active).rank
    omega

theorem bound : k ≤ v.n := by
  cases x with
  | empty => unfold limit rest; split <;> omega
  | frame t _ _ _ _ _ active =>
    have := (t.points active).rank
    unfold at_; split <;> omega

theorem agree (same : ∀ i, floor ≤ i → i < used → out i = path i) : Stack v r floor cap out used k := by
  induction x with
  | empty low => exact .empty low
  | frame t links older size n p lt ih =>
    have room := older.index
    refine .frame t links (ih (fun i a b => same _ a (by omega))) size ?_ ?_ lt
    · rw [same _ (by omega) (by omega),n]
    · rw [same _ (by omega) (by omega),p]

end Stack

end Traversal

end ViveProofs.Libraries.BTree
