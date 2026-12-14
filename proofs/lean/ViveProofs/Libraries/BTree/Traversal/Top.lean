-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Tape

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

def Tape.pop (s : Tape) := Tape.mk s.path (s.used-2)

def Tape.move (s : Tape) (i : Nat) : Tape := ⟨s.path.write (s.used-1) i,s.used⟩

structure Top (g : Region) (s : Tape) where
  addr : Nat
  lo : Nat
  hi : Nat
  height : Nat
  pos : Nat
  node : Node g.v addr lo hi
  links : Links node height
  used : 2 ≤ s.used
  head : s.path.map s.pop.used = frameHead node g.r
  key : s.path.map (s.pop.used+1) = frameKey node g.r pos
  live : pos < node.count
  ready : g.Ready s.pop (g.rest lo hi)
  space : g.space s.pop height

namespace Top

variable {g : Region} {s : Tape} (x : Top g s)

abbrev rank := x.node.rank x.pos

theorem read (h : g.Ready s k) (active : k ≠ g.limit) : ∃ x : Top g s, k = g.at_ x.rank := by
  obtain ⟨path,used⟩ := s
  obtain ⟨fit,len,st⟩ := h
  change Stack g.v g.r g.floor g.cap path.map used k at st
  cases st with
  | empty _ => exact (active rfl).elim
  | @frame a l h z d i node links prior space n p live =>
    refine ⟨⟨a,l,h,z,i,node,links,?_,?_,?_,live,?_,?_⟩,rfl⟩
    · change 2 ≤ d+2; omega
    · exact n
    · exact p
    · exact ⟨fit,len,prior⟩
    · exact space

abbrev child := Traversal.child g.r x.pos
abbrev cont := remains g.r x.pos x.node.count
abbrev following := next g.r x.pos
abbrev start := x.node.left x.child
abbrev stop := x.node.right x.child
abbrev post := g.past x.rank
abbrev slot := g.v.slot x.rank

include x in
theorem enough : s.pop.used+2 ≤ s.path.size := by
  have hi := x.space
  have len := x.ready.length
  have := x.links.positive x.node
  unfold Region.space at hi
  change g.cap ≤ s.path.size at len
  omega

theorem value : g.v.Points (x.addr+1+x.pos) x.rank := x.node.points x.live

theorem limit_ : x.child ≤ x.node.count := child_low _ _ x.live

structure Pending (out : Tape) : Prop where
  ready : g.Ready out (g.rest x.start x.stop)
  space : g.space out (x.height-1)
  edit : g.Changed s out

private theorem writeBack (p : Indices) (j : Nat) (inside : j < p.size) :
    p.write j (p.map j) = p := by
  have same : Resident.Stable.put p.table j (p.map j) = p.table := by
    have low : j < p.table.size := inside
    apply Array.ext_getElem?
    intro i
    by_cases at_ : j = i
    · subst i
      simp [Resident.Stable.put,Indices.map,Resident.Stable.index,low]
    · exact Resident.Stable.outside_put at_
  simp [Indices.write,same]

/-- Keeping the top frame only writes its new second word. -/
private theorem replace :
    s.pop.push x.node g.r x.following = s.move (frameKey x.node g.r x.following) := by
  have room := x.enough
  have used := x.used
  unfold Tape.push Tape.move
  change Tape.mk ((s.path.write s.pop.used _).write _ _) _ = _
  rw [←x.head,writeBack s.path s.pop.used (by omega)]
  simp only [Tape.pop]
  rw [show s.used-2+1 = s.used-1 by omega,show s.used-2+2 = s.used by omega]

theorem keep (more : x.cont) : x.Pending (s.move (frameKey x.node g.r x.following)) := by
  rw [←x.replace]
  obtain ⟨ok,changed⟩ := x.ready.push x.node x.links x.space (next_low x.node g.r x.live more)
  have size := x.space
  have z := x.links.positive x.node
  have same : g.rest x.start x.stop = g.at_ (x.node.rank x.following) := continue_ _ _ more
  refine ⟨same ▸ ok,?_,changed⟩
  unfold Region.space at size
  change s.pop.used+2+2*(x.height-1) ≤ g.cap
  omega

theorem pop (no : ¬x.cont) : x.Pending s.pop := by
  have room := x.space
  have same : g.rest x.start x.stop = g.rest x.lo x.hi := ascend _ _ no
  exact ⟨same ▸ x.ready,by unfold Region.space at *; omega,.refl⟩

theorem nextRank : g.first x.start x.stop = x.post := pushed _ _ x.live

theorem finish (marker : x.node.child 0 = 0) : g.rest x.start x.stop = x.post := by
  have same {z} (h : Links x.node z) : x.start = x.stop := by
    cases h with
    | leaf _ equal => exact equal _ x.limit_
    | branch _ _ kids => exact ((kids _ (Nat.zero_le _)).nonzero marker).elim
  have closed := same x.links
  rw [←x.nextRank,closed]
  simp [Region.first,Region.rest,first,rest]

theorem descend (live : x.node.child 0 ≠ 0) : Tree g.v (x.node.child x.child) x.start x.stop (x.height-1) := by
  have child_ {z} (h : Links x.node z) : Tree g.v (x.node.child x.child) x.start x.stop (z-1) := by
    cases h with
    | leaf marker _ => exact (live marker).elim
    | branch _ _ kids => exact kids _ x.limit_
  exact child_ x.links

end Top

end Traversal

end ViveProofs.Libraries.BTree
