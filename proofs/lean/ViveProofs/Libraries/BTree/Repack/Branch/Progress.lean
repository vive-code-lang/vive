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

/-- Finished children form the right suffix of the row. Its
    descendants occupy the suffix of the allocated interval. -/
structure Tail (t : Size a (h+1) n) (s : Store) (w : Indices) (lo top stop i : Nat) (row : Pages.Row) : Prop where
  count : i+row.count=t.keys
  end_ : t.left lo i+row.slots.length=lo+n
  keys : Pages.Binds s (t.left lo i) row.slots
  nodes : Inventory row.pages (address top i) stop
  read : Pages.Read w (a+i) (h+1) row
  kids : ∀ u, u.size=w.size → (∀ j, address top i≤j → j<stop → u.map j=w.map j) → Pages.Family u (h+1) row

def Finished (t : Size a (h+1) n) (s : Store) (w : Indices) (lo top stop i : Nat) :=
  (i=t.width ∧ stop=address top i) ∨ ∃ r, Tail t s w lo top stop i r

theorem Finished.move (x : Finished t s w lo top stop i) (size : z.size=w.size)
    (keep : ∀ j, a+i<j ∧ j<a+20 ∨ address top i≤j ∧ j<stop → z.map j=w.map j) :
    Finished t s z lo top stop i := by
  rcases x with empty|⟨r,g⟩
  · exact .inl empty
  have := t.narrow
  have := g.count
  have read : Pages.Read z (a+i) (h+1) r := g.read.moved (fun _ low => keep _ (by omega)) (fun _ low _ => keep _ (by omega))
  exact .inr ⟨r,g.count,g.end_,g.keys,g.nodes,read,fun u same cells =>
    g.kids u (same.trans size) (fun j low hi => (cells j low hi).trans (keep _ (.inr ⟨low,hi⟩)))⟩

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
  kids : Finished t s out lo top stop boundary

theorem Progress.init (ready : Queue.Prepared t w z top next t.keys)
    (last : z.map (a+10+t.keys) = address top t.keys) :
    Progress t s w lo top next z (address top t.width) t.keys (t.keys+1) := by
  have keys : t.keys+1 = t.width := by have := t.positive; unfold Size.keys; omega
  have high := t.capacity
  refine ⟨ready.id_,ready.size,by omega,?_,?_,?_,ready.header,?_,ready.waiting,by omega,.inl ⟨keys,by rw [keys]⟩⟩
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
