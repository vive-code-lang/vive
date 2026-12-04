-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Arena

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

/-- A node covers [lo,hi). Its entries separate the intervals
    occupied by its children. A degree-five node has at most nine
    entries and ten child addresses in a twenty-word region. -/
structure Node (v : Arena) (addr lo hi : Nat) where
  range : lo ≤ hi
  last : hi ≤ v.n
  addr_ : 0 < addr
  size : addr+20 ≤ v.nodes.size
  count : Nat
  width : count ≤ 9
  header : v.cell addr = count
  rank : Nat → Nat
  inside : ∀ i, i < count → lo ≤ rank i ∧ rank i < hi
  ordered : ∀ i j, i < j → j < count → rank i < rank j
  binding : ∀ i, i < count → v.cell (addr+1+i) = v.slot (rank i)

namespace Node

variable (x : Node v addr lo hi)

def left (i : Nat) := if i = 0 then lo else x.rank (i-1)+1
def right (i : Nat) := if i < x.count then x.rank i else hi
def child (_x : Node v addr lo hi) (i : Nat) := v.cell (addr+10+i)

theorem links (k : i ≤ x.count) : addr+10+i < v.nodes.size := by have := x.width; have := x.size; omega
theorem base (x : Node v addr lo hi) : addr < v.nodes.size := by have := x.size; omega

theorem points (low : i < x.count) : v.Points (addr+1+i) (x.rank i) := by
  have := x.width
  have := x.size
  exact ⟨by omega,by omega,Nat.lt_of_lt_of_le (x.inside i low).2 x.last,x.binding i low⟩

theorem previous (positive : 0 < i) (bound : i ≤ x.count) : v.Points (addr+i) (x.left i - 1) := by
  simpa [left,show i ≠ 0 by omega,show addr+1+(i-1) = addr+i by omega] using x.points (i:=i-1) (by omega)

theorem following (active : i < x.count) : v.Points (addr+1+i) (x.right i) := by simpa [right,active] using x.points active

theorem between (low : i ≤ x.count) : lo ≤ x.left i ∧ x.left i ≤ x.right i ∧ x.right i ≤ hi := by
  unfold left right
  have := x.range
  by_cases first : i = 0 <;> by_cases last : i < x.count
  · rw [if_pos first,if_pos last]
    have := x.inside i last
    omega
  · rw [if_pos first,if_neg last]
    omega
  · rw [if_neg first,if_pos last]
    have := x.inside i last
    have := x.inside (i-1) (by omega)
    have := x.ordered (i-1) i (by omega) last
    omega
  · rw [if_neg first,if_neg last]
    have := x.inside (i-1) (by omega)
    omega

end Node

/-- In a leaf the first child word is zero. Inactive links in a
    reused region may contain earlier child addresses. All children
    of a branch are one level shorter and hold at least four keys. -/
inductive Tree (v : Arena) : Nat → Nat → Nat → Nat → Prop where
  | leaf (node : Node v addr lo hi) (marker : node.child 0 = 0)
      (closed : ∀ i, i ≤ node.count → node.left i = node.right i) : Tree v addr lo hi 1
  | branch (node : Node v addr lo hi) (live : 0 < node.count) (filled : ∀ i, i ≤ node.count → 4 ≤ v.cell (node.child i))
      (kids : ∀ i, i ≤ node.count → Tree v (node.child i) (node.left i) (node.right i) height) :
      Tree v addr lo hi (height+1)

theorem Tree.nonzero {depth : Nat} (t : Tree v addr lo hi depth) : addr ≠ 0 := by
  cases t with
  | leaf node _ _ | branch node _ _ _ => have := node.addr_; omega

theorem Tree.filled {depth : Nat} (t : Tree v addr lo hi depth) (live : 0 < v.cell addr) : lo < hi := by
  cases t with
  | leaf node _ _ | branch node _ _ _ =>
    have ⟨a,b⟩ := node.inside 0 (node.header ▸ live)
    omega

def Valid (v : Arena) := (v.root = 0 ∧ v.nodes.size = 0 ∧ v.n = 0) ∨ ∃ depth, Tree v v.root 0 v.n depth

end ViveProofs.Libraries.BTree
