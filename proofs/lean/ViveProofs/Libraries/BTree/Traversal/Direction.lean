-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Tree

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

def first (r : UInt64) (lo hi : Nat) := if r = 0 then lo else hi
def rest (r : UInt64) (lo hi : Nat) := if r = 0 then hi else lo
def limit (v : Arena) (r : UInt64) := rest r 0 v.n

/-- Positions are cuts between successive ranks. The cut immediately
    before visiting rank i depends on the direction of traversal. -/
def at_ (r : UInt64) (i : Nat) := if r = 0 then i else i+1
def past (r : UInt64) (i : Nat) := if r = 0 then i+1 else i
def leading (r : UInt64) (count : Nat) := if r = 0 then 0 else count-1
def edge (r : UInt64) (count : Nat) := if r = 0 then 0 else count
def child (r : UInt64) (pos : Nat) := if r = 0 then pos+1 else pos
def next (r : UInt64) (pos : Nat) := if r = 0 then pos+1 else pos-1
def remains (r : UInt64) (pos cnt : Nat) := if r = 0 then pos+1 < cnt else pos ≠ 0

theorem at_inj (h : at_ r i = at_ r j) : i = j := by unfold at_ at h; split at h <;> omega
theorem ahead (v : Arena) (r : UInt64) (lt : i < v.n) : at_ r i ≠ limit v r := by
  unfold at_ limit rest; split <;> omega

variable {v : Arena} (t : Node v a l h) (r : UInt64)

theorem outer : first r (t.left (edge r t.count)) (t.right (edge r t.count)) = first r l h := by
  unfold edge first
  split <;> simp [Node.left,Node.right]

theorem begin_ (live : t.count ≠ 0) :
    rest r (t.left (edge r t.count)) (t.right (edge r t.count)) = at_ r (t.rank (leading r t.count)) := by
  by_cases running : r = 0 <;> simp [edge,rest,at_,leading,running,Node.left,Node.right,live,Nat.pos_of_ne_zero live]

theorem edge_low : edge r t.count ≤ t.count := by unfold edge; split <;> omega
theorem leading_low (nz : t.count ≠ 0) : leading r t.count < t.count := by unfold leading; split <;> omega

variable (pos : i < t.count)
include pos

theorem child_low : child r i ≤ t.count := by unfold child; split <;> omega

theorem pushed : first r (t.left (child r i)) (t.right (child r i)) = past r (t.rank i) := by
  by_cases forward : r = 0 <;> simp [first,child,past,forward,Node.left,Node.right,pos]

theorem next_low (yes : remains r i t.count) : next r i < t.count := by
  by_cases fwd : r = 0 <;> simp [remains,fwd] at yes <;> simp [next,fwd] <;> omega

omit pos

theorem continue_ (yes : remains r i t.count) :
    rest r (t.left (child r i)) (t.right (child r i)) = at_ r (t.rank (next r i)) := by
  by_cases forward : r = 0 <;> simp [remains,forward] at yes <;> simp [rest,child,at_,next,forward,Node.left,Node.right,yes]

theorem ascend (no : ¬remains r i t.count) :
    rest r (t.left (child r i)) (t.right (child r i)) = rest r l h := by
  by_cases forward : r = 0
  · have ended : ¬i+1 < t.count := by simpa [remains,forward] using no
    simp [rest,child,forward,Node.right,ended]
  · have ended : i = 0 := by simpa [remains,forward] using no
    simp [rest,child,forward,Node.left,ended]

end Traversal

end ViveProofs.Libraries.BTree
