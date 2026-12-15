-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Locate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Locate

inductive Match (t : Node v a l h) (x : Query v) (k : Nat) : Nat → Option UInt64 → Prop where
  | equal (live : i < t.count) (tie : v.Tied x.needle (t.rank i)) : Match t x k i (some (v.slot (t.rank i)).toUInt64)
  | gap (edge : i ≤ t.count) (inside : t.inside_ i k) : Match t x k i none

/-- Scanning all the keys either meets the query or chooses the child
    that contains its cut. -/
theorem match_ {v : Arena} {x : Query v} {t : Node v a l h} (cut : x.Cut k)
    (trace : Trace t x.needle t.count j i slot) (lo : t.left j ≤ k) (hi : k ≤ h) :
    Match t x k i slot := by
  induction trace with
  | past => exact .gap (Nat.le_refl _) ⟨lo,by simpa [Node.right] using hi⟩
  | above live cmp => exact .gap (Nat.le_of_lt live) ⟨lo,t.stayLeft live (cut.gt (t.points live).rank cmp)⟩
  | tied live cmp => exact .equal live ((v.toStore.tag cmp).mp rfl)
  | skip live cmp _ ih => exact ih (t.moveRight (cut.lt (t.points live).rank cmp))

/-- Reverse search at child zero wraps to the largest word. Both
    directions use one unsigned test against the node count. -/
def candidate (rev : UInt64) (i : Nat) :=
  if rev = 0 then i else if i = 0 then UInt64.size-1 else i-1

theorem fits (rev : UInt64) (bound : i < UInt64.size) : candidate rev i < UInt64.size := by
  unfold candidate
  split
  · exact bound
  · split <;> omega

theorem edge (rev : UInt64) (i : Nat) :
    i.toUInt64 - (if rev=0 then 0 else 1) = (candidate rev i).toUInt64 := by
  by_cases fwd : rev=0
  · simp [candidate,fwd]
  · rw [if_neg fwd,candidate,if_neg fwd]
    split
    · subst i
      decide
    · exact Library.word_sub (show 1 ≤ i by omega)

theorem present {t : Node v a l h} (live : candidate rev i < t.count) :
    (rev = 0 ∧ candidate rev i = i) ∨ (rev ≠ 0 ∧ i = candidate rev i+1) := by
  by_cases fwd : rev=0
  · exact .inl ⟨fwd,by simp [candidate,fwd]⟩
  · have width := t.width
    have cap : 9 < UInt64.size := by decide
    simp only [candidate,if_neg fwd] at live ⊢
    split at live <;> simp_all <;> omega

theorem missing {t : Node v a l h} (edge : i ≤ t.count) (no : ¬candidate rev i < t.count) :
    (rev = 0 ∧ ¬i < t.count) ∨ (rev ≠ 0 ∧ i = 0) := by
  by_cases fwd : rev=0
  · exact .inl ⟨fwd,by simpa [candidate,fwd] using no⟩
  · right
    refine ⟨fwd,?_⟩
    by_cases eq : i=0
    · exact eq
    · simp only [candidate,if_neg fwd,if_neg eq] at no
      omega

theorem select (site : q.code[pc]? = some (.step (.select .eq dst src (.lit 0) (.lit 0) (.lit 1)) y z))
    (rev : UInt64) (read : readArg (packed n s) src = .ok rev)
    (next : At p pol q n y m (s.put dst (if rev=0 then 0 else 1)) P) :
    At p pol q n pc m s P := by
  refine At.selectEq site rev 0 1 read rfl rfl ?_ ?_
  · intro yes; simpa only [if_pos yes] using next
  · intro no; simpa only [if_neg no] using next

end Locate

end ViveProofs.Libraries.BTree
