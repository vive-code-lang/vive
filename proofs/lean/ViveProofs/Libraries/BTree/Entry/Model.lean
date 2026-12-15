-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Lookup
import ViveProofs.Libraries.BTree.Model.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

def query (x : Lookup v) : Query v := ⟨x.needle,x.ready,0,0⟩

/-- Keep the insertion cut alongside the unique resident rank on a hit. -/
structure Needle (v : Arena) extends Lookup v where
  place : Nat
  cut : (query toLookup).Cut place

theorem Needle.chosen (v : Arena) (key : Value) (ok : v.projection.Ready key) :
    ∃ x : Needle v, x.needle = key := by
  obtain ⟨y,rfl⟩ := Lookup.exists_ v key ok
  obtain ⟨k,cut⟩ := (query y).exists_cut
  exact ⟨⟨y,k,cut⟩,rfl⟩

structure Window (x : Needle v) (lo hi : Nat) : Prop where
  lower : lo ≤ x.place
  upper : x.place ≤ hi
  mayHit : x.toLookup.between lo hi

def below (x : Needle v) (t : Node v a l h) (p : Nat) := Window x (t.left p) (t.right p)
def span (x : Needle v) (t : Node v a l h) (i j : Nat) := Window x (t.left i) (t.right j)

namespace Window
variable {v : Arena} {x : Needle v} {t : Node v a l h}
theorem whole (x : Needle v) : Window x 0 v.n := ⟨Nat.zero_le _,x.cut.1,x.toLookup.all⟩
theorem empty (s : Window x l h) (eq : l=h) : x.rank = none ∧ x.place=l := by
  obtain ⟨small,big,yes⟩ := s
  exact ⟨yes.empty eq,by omega⟩

theorem full (s : Window x l h) : span x t 0 t.count := by
  simpa [span,Node.left,Node.right] using s

/-- Comparing one separator narrows one side of both the insertion cut
    and the possible resident rank. -/
theorem moveRight (s : Window x lo hi) (live : i < t.count)
    (tag : Rank v.order (v.key (t.rank i)) x.needle 0) : Window x (t.left (i+1)) hi := by
  have rank := (t.points live).rank
  refine ⟨t.moveRight (x.cut.lt rank tag),s.upper,fun j hit => ⟨?_,(s.mayHit j hit).2⟩⟩
  have lt := x.toLookup.less rank tag hit
  simp [Node.left]; omega

theorem stayLeft (s : Window x lo hi) (live : i < t.count)
    (tag : Rank v.order (v.key (t.rank i)) x.needle 2) : Window x lo (t.right i) := by
  refine ⟨s.lower,t.stayLeft live (x.cut.gt (t.points live).rank tag),fun j hit => ⟨(s.mayHit j hit).1,?_⟩⟩
  simpa [Node.right,live] using x.toLookup.more tag hit
end Window

inductive Choice (x : Needle v) (t : Node v a l h) : Nat → Option UInt64 → Prop where
  | child (good : i ≤ t.count) (window : below x t i) : Choice x t i none
  | found (live : i<t.count) (yes : x.rank = some (t.rank i)) : Choice x t i (some (v.slot (t.rank i)).toUInt64)

inductive Gap (v : Arena) (rank : Nat) : Nat → Nat → Prop where
  | fresh (no : v.root=0 ∧ v.nodes.size=0 ∧ v.n=0) (eq : rank=0) : Gap v rank 0 0
  | leaf (t : Node v a l h) (marker : t.child 0=0) (at_ : pos ≤ t.count) (cut : t.left pos=rank ∧ t.right pos=rank) :
      Gap v rank a pos

inductive Selected (x : Needle v) : Nat → Nat → Option UInt64 → Prop where
  | absent (miss : x.rank = none) (where_ : Gap v x.place a i) : Selected x a i none
  | found (node : Node v a l h) (within : i < node.count) (hit : x.rank = some (node.rank i)) :
      Selected x a i (some (v.slot (node.rank i)).toUInt64)

theorem Selected.happens (h : Selected x a i slot) : slot.isSome = x.rank.isSome := by
  cases h with
  | absent miss _ => rw [miss];rfl
  | found _ _ eq => rw [eq];rfl

end Entry

end ViveProofs.Libraries.BTree
