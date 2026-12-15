-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Queue.Allocate

namespace ViveProofs.Libraries.BTree.Repack

open Resident.Stable (Indices)

namespace Size

variable (t : Size a (h+1) n)

def left (lo i : Nat) := lo+t.offset i
def right (lo i : Nat) := t.left lo i+t.len i
theorem first (lo : Nat) : t.left lo 0 = lo := by simp [left,offset]
theorem middle (lo i : Nat) : t.left lo (i+1) = t.right lo i+1 := by
  unfold right left
  rw [t.step]
  omega
theorem endRank (lo : Nat) : t.right lo t.keys = lo+n := by
  have end_ := t.end_
  have last := t.middle lo t.keys
  have keys : t.keys+1 = t.width := by have := t.positive; unfold keys; omega
  rw [keys,left,end_] at last
  omega
theorem rankOrder (lo : Nat) (lt : i < j) : t.right lo i < t.right lo j := by
  have ordered := t.ordered (show i+1<j+1 by omega)
  have first := t.middle lo i
  have last := t.middle lo j
  unfold left at first last
  omega
theorem ranks (lo : Nat) (low : i ≤ t.keys) : lo ≤ t.left lo i ∧ t.left lo i ≤ t.right lo i ∧ t.right lo i ≤ lo+n := by
  refine ⟨by unfold left; omega,by unfold right; omega,?_⟩
  have last := t.endRank lo
  by_cases eq : i=t.keys
  · rw [eq,last]; exact Nat.le_refl _
  have := t.rankOrder lo (show i < t.keys by omega)
  omega

theorem narrow : t.keys ≤ 9 := by have := t.digits; unfold keys; omega
theorem childEnd (top : Nat) (i : Nat) (ok : i ≤ t.keys) : address top i+20 ≤ address top t.width := by
  unfold keys at ok
  unfold address
  have := t.positive
  omega

end Size

namespace Branch

variable {t : Size a (h+1) n}

structure Child (t : Size a (h+1) n) (s : Store) (w : Indices) (lo top stop i : Nat) : Prop where
  filled : 4 ≤ w.map (address top i)
  tree : ∀ v, View s w (address top i) (address top t.width) stop v →
    Tree v (address top i) (t.left lo i) (t.right lo i) (h+1)

theorem Child.move (old : Child t s w lo top stop i) (size : z.size = w.size) (later : stop ≤ high)
    (kept : ∀ j, area (address top i) (address top t.width) stop j → z.map j = w.map j) :
    Child t s z lo top high i := by
  refine ⟨?_,?_⟩
  · rw [kept _ (.inl ⟨by omega,by omega⟩)]; exact old.filled
  intro v view
  refine old.tree v ⟨view.data,view.size.trans size,?_⟩
  intro j hit
  rw [view.same j (by unfold area at *; omega),kept j hit]

/-- Children from the right boundary onward are finished. Keys
    before the front still point to deferred children on the left. -/
structure Progress (t : Size a (h+1) n) (s : Store) (w : Indices) (lo top next : Nat)
    (out : Indices) (stop front boundary : Nat) : Prop where
  id_ : out.id_ = w.id_
  size : out.size = w.size
  lower : address top t.width ≤ stop
  bound : stop+t.budget boundary ≤ top+5*credit a n
  aligned : stop%20 = top%20
  outside : ∀ j, ¬area a top stop j → out.map j = w.map j
  header : out.map a = t.keys
  edge : ∀ i, i ≤ t.keys → out.map (a+10+i) = address top i
  waiting : ∀ i, i < front → Deferred out (a+1+i) (address top i) (t.len i) h (prior a next i)
  key : ∀ i, front ≤ i → i < t.keys → out.map (a+1+i) = s.slot (t.right lo i)
  kids : ∀ i, boundary ≤ i → i ≤ t.keys → Child t s out lo top stop i

theorem Progress.init (ready : Queue.Prepared t w z top next t.keys)
    (last : z.map (a+10+t.keys) = address top t.keys) :
    Progress t s w lo top next z (address top t.width) t.keys (t.keys+1) := by
  have keys : t.keys+1 = t.width := by have := t.positive; unfold Size.keys; omega
  have high := t.capacity
  refine ⟨ready.id_,ready.size,by omega,?_,?_,?_,ready.header,?_,ready.waiting,by omega,by omega⟩
  · rw [keys]; unfold address; omega
  · unfold address; omega
  · intro j miss
    apply ready.untouched
    unfold area address at *
    omega
  intro i low
  by_cases end_ : i=t.keys
  · subst i; exact last
  rw [show a+10+i = a+1+i+9 by omega]
  exact (ready.waiting i (by omega)).edge

end Branch

end ViveProofs.Libraries.BTree.Repack
