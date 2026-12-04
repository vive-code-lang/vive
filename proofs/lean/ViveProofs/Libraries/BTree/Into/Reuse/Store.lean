-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Model
import ViveProofs.Libraries.BTree.Into.Tracks

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Reuse

def sized (v : Arena) := v.root ≠ 0 → 40 ≤ v.nodes.size

def reset (xs : Indices) := (xs.write 20 0).write 30 0

def nodes (v : Arena) := if v.root=0 then v.nodes else reset v.nodes

abbrev active (v : Arena) := decide (v.root≠0)
abbrev fields (v : Arena) (s : Cursor) := Vacancy.fields (nodes v) s.path s.cells (active v)
abbrev image (v : Arena) (s : Cursor) := Value.record (fields v s)

theorem same (v : Arena) : v.nodes.Same (nodes v) := by
  unfold nodes
  split
  · exact .refl _
  · exact ⟨rfl,by simp [reset]⟩

theorem root_ok (h : Shape v z) : v.root < UInt64.size ∧ (v.root = 0 → v.nodes.size = 0) := by
  rcases h with ⟨nil_,empty,_⟩ | h
  · simp [nil_,empty,UInt64.size]
  · have n := h.nonzero
    refine ⟨?_,fun bad => (n bad).elim⟩
    have loc {a l r z} (t : Tree v a l r z) : a < v.nodes.size := by
      cases t with
      | leaf t _ _ => have := t.size; omega
      | branch t _ _ _ => have := t.size; omega
    exact Nat.lt_trans (loc h) v.words

def model (fit : Fits v z) (enough : sized v) (ok : Consuming v s x) (none_ : ¬x.live) : Vacancy.Storage where
  slots := ⟨s.cells,by rw [ok.items.size]; exact v.width,ok.items.vacant none_⟩
  nodes := nodes v
  links := s.path
  allocated := active v
  words := by rw [(same v).size]; exact v.words
  capacity := by rw [ok.same.size]; exact fit.path
  unused := by
    intro no
    have eq : v.root=0 := by simpa [active] using no
    rw [(same v).size]
    exact (root_ok fit.tree).2 eq
  rooted := by
    intro yes
    have ne : v.root ≠ 0 := of_decide_eq_true yes
    have room := enough ne
    rw [(same v).size]
    refine ⟨room,?_,?_⟩
    · simp only [nodes,if_neg ne,reset]
      rw [Indices.kept _ (by decide : 30 ≠ 20)]
      exact Indices.at_write _ (by omega) (by decide)
    · simp only [nodes,if_neg ne,reset]
      exact Indices.at_write _ (by rw [Indices.size_write]; omega) (by decide)

theorem valid (fit : Fits v z) (enough : sized v) (ok : Consuming v s x) (no : ¬x.live) :
    ∃ a : Arena, a.object = image v s ∧ Valid a ∧ a.projection = v.projection ∧ a.n = 0 ∧
      v.nodes.Same a.nodes ∧ v.links.Same a.links ∧ a.cells = s.cells :=
  ⟨(model fit enough ok no).model v.projection,rfl,(model fit enough ok no).valid _,rfl,rfl,same v,ok.same,rfl⟩

end Reuse

end Into

end ViveProofs.Libraries.BTree
