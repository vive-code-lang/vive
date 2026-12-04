-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Worker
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
def linear (x : Needle v) (t : Node v a l h) (p : Nat) := Window x (t.left p) (t.rank (t.count-1))

namespace Window
variable {v : Arena} {x : Needle v} {t : Node v a l h}
theorem whole (x : Needle v) : Window x 0 v.n := ⟨Nat.zero_le _,x.cut.1,x.toLookup.all⟩
theorem empty (s : Window x l h) (eq : l=h) : x.rank = none ∧ x.place=l := by
  obtain ⟨small,big,yes⟩ := s
  exact ⟨yes.empty eq,by omega⟩

theorem none_ (s : Window x l h) (e : t.count=0) : below x t 0 := by simpa [below,Node.left,Node.right,e] using s

theorem upperChild (s : Window x l h) (pos : 0 < t.count)
    (tag : Rank v.order (v.key (t.rank (t.count-1))) x.needle 0) : below x t t.count := by
  have lt := x.cut.lt (t.points (i:=t.count-1) (by omega)).rank tag
  exact ⟨by simp [Node.left,show t.count≠0 by omega];omega,by simpa [Node.right] using s.upper,
    x.toLookup.lastChild s.mayHit (by omega) tag⟩

theorem first (s : Window x l h) (pos : 0 < t.count)
    (tag : Rank v.order (v.key (t.rank (t.count-1))) x.needle 2) : linear x t 0 :=
  ⟨s.lower,x.cut.gt (t.points (by omega)).rank tag,x.toLookup.firstLinear s.mayHit tag⟩

theorem next_ (s : linear x t i) (h : i < t.count) (tag : Rank v.order (v.key (t.rank i)) x.needle 0) :
    linear x t (i+1) := ⟨t.moveRight (x.cut.lt (t.points h).rank tag),s.upper,x.toLookup.step s.mayHit h tag⟩

theorem lowerChild (s : linear x t i) (h : i < t.count) (tag : Rank v.order (v.key (t.rank i)) x.needle 2) :
    below x t i := ⟨s.lower,t.stayLeft h (x.cut.gt (t.points h).rank tag),x.toLookup.select s.mayHit h tag⟩

theorem boundary (s : linear x t i) (h : i < t.count) (eq : t.count-1=i) : below x t i := by
  simpa [below,linear,Node.right,h,eq] using s
end Window

inductive Choice (x : Needle v) (t : Node v a l h) : Bool → Nat → UInt64 → Prop where
  | child (good : i ≤ t.count) (window : below x t i) : Choice x t false i hit
  | found (live : i<t.count) (yes : x.rank = some (t.rank i)) : Choice x t true i (v.slot (t.rank i)).toUInt64

inductive Gap (v : Arena) (rank : Nat) : Nat → Nat → Prop where
  | fresh (no : v.root=0 ∧ v.nodes.size=0 ∧ v.n=0) (eq : rank=0) : Gap v rank 0 0
  | leaf (t : Node v a l h) (marker : t.child 0=0) (at_ : pos ≤ t.count) (cut : t.left pos=rank ∧ t.right pos=rank) :
      Gap v rank a pos

inductive Selected (x : Needle v) : Bool → Nat → Nat → UInt64 → Prop where
  | absent (miss : x.rank = none) (where_ : Gap v x.place a i) : Selected x false a i code_
  | found (node : Node v a l h) (within : i < node.count) (hit : x.rank = some (node.rank i)) :
      Selected x true a i (v.slot (node.rank i)).toUInt64

theorem Selected.happens (h : Selected x ok a i code_) : ok = x.rank.isSome := by
  cases h with
  | absent miss _ => rw [miss];rfl
  | found _ _ eq => rw [eq];rfl

end Entry

end ViveProofs.Libraries.BTree
