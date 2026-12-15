-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Fields

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)

def src (x : Site) (back : Bool) := if back then x.right else x.right+1
def dst (x : Site) (back : Bool) := if back then x.right+1 else x.right
def suffix (x : Site) (back : Bool) (w : Indices) := if back then 4 else w.map x.right-1

/-- Both forms of the rotation preserve a prefix in the left
    page and shift a suffix within the right page. -/
structure Cells (x : Site) (back : Bool) (w u : Indices) : Prop where
  parent : u.map (x.point+1) = up x back w
  key : u.map (targetKey x back) = x.slot w
  link : x.first w ≠ 0 → u.map (targetEdge x back) = edge x back w
  root : ∀ i, x.parent ≤ i → i < x.parent+20 → i ≠ x.point+1 → u.map i = w.map i
  left : ∀ i, x.left < i → i < x.left+20 → i ≠ targetKey x back → i ≠ targetEdge x back → u.map i = w.map i
  marker : x.first w = 0 → u.map (x.right+10) = 0
  keys : ∀ i, i < suffix x back w → u.map (dst x back+1+i) = w.map (src x back+1+i)
  edges : ∀ i, i ≤ suffix x back w → x.first w ≠ 0 → u.map (dst x back+10+i) = w.map (src x back+10+i)

variable {w t u : Indices} {x : Site} {back : Bool}

theorem Cells.updated (g : Cells x back w t) (r : x.Room w) (max_ : suffix x back w ≤ 8)
    (count_ : Counts x back w t u) : Cells x back w u := by
  have a := r.root.apart r.left r.pl
  have b := r.root.apart r.right r.pr
  have c := r.left.apart r.right r.lr
  unfold Apart at a b c
  have := bounds r
  have key : targetKey x back=x.left+5 ∨ targetKey x back=x.right+1 := by unfold targetKey;split <;> omega
  have edge_ : targetEdge x back=x.left+15 ∨ targetEdge x back=x.right+10 := by unfold targetEdge;split <;> omega
  have dest : x.right ≤ dst x back ∧ dst x back ≤ x.right+1 := by unfold dst;split <;> omega
  have save := count_.kept
  exact ⟨(save _ (by omega) (by omega)).trans g.parent,(save _ (by omega) (by omega)).trans g.key,
    fun on => (save _ (by omega) (by omega)).trans (g.link on),
    fun i lo hi no => (save _ (by omega) (by omega)).trans (g.root i lo hi no),
    fun i lo hi k e => (save _ (by omega) (by omega)).trans (g.left i lo hi k e),
    fun leaf => (save _ (by omega) (by omega)).trans (g.marker leaf),
    fun i low => (save _ (by omega) (by omega)).trans (g.keys i low),
    fun i low on => (save _ (by omega) (by omega)).trans (g.edges i low on)⟩

end ViveProofs.Libraries.BTree.Pages.Lend
