-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Order
import ViveProofs.Libraries.BTree.Insert.Leaf.Slot

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference IndexedSort
open Store (skip)
variable {v : Arena}

def splice (f : Nat → α) (i : Nat) (x : α) (j : Nat) :=
  if j=i then x else f (if j<i then j else j-1)

@[simp] theorem put (f : Nat → α) (i : Nat) (x : α) : splice f i x i=x := if_pos rfl

@[simp] theorem other (f : Nat → α) (i j : Nat) (x : α) : splice f i x (skip i j)=f j := by
  unfold splice
  rw [if_neg (Store.skip_ne i j)]
  by_cases small : j<i
  · simp [skip,small]
  simp [skip,small,show ¬j+1<i by omega]

theorem rank (hi : i ≤ n) (lt : j<n+1) : j=i ∨ ∃ k, k<n ∧ j=skip i k := by
  by_cases eq : j=i
  · exact .inl eq
  obtain ⟨k,live,same⟩ := Store.skip_all lt (show i<n+1 by omega) eq
  exact .inr ⟨k,by omega,same.symm⟩

/-- Insert exactly the candidate pair at one vacant address.
    Survivors shift ranks but keep their sparse locations. -/
def store (v : Arena) (key val : Value) (i : Nat) (c : Cut v.toStore key i) (space : Space v) : Store where
  projection := v.projection
  n := v.n+1
  cells := v.cells.set! (pick v) (some (.record [key,val]))
  slot := splice v.slot i (pick v)
  key := splice v.key i key
  value := splice v.value i val
  width := by simpa using v.width
  length := by have := space.room;simp;omega
  unique := by
    intro j k lo hi eq
    rcases rank c.bound lo with rfl | ⟨a,ha,rfl⟩ <;>
      rcases rank c.bound hi with rfl | ⟨b,hb,rfl⟩ <;> simp only [put,other] at eq
    · rfl
    · exact (space.distinct hb eq).elim
    · exact (space.distinct ha eq.symm).elim
    rw [v.unique _ _ ha hb eq]
  resident := by
    intro j low
    rcases rank c.bound low with rfl | ⟨k,hk,rfl⟩
    · simp [space.inside]
    simpa [space.distinct hk] using v.resident k hk
  complete := by
    intro slot held
    by_cases here : pick v=slot
    · exact ⟨i,Nat.lt_succ_of_le c.bound,(put ..).trans here⟩
    have old : v.cells[slot]?.join.isSome := by simpa [here] using held
    obtain ⟨j,low,eq⟩ := v.complete slot old
    exact ⟨skip i j,by unfold skip;split <;>omega,(other ..).trans eq⟩
  valid := by
    intro j low
    rcases rank c.bound low with rfl | ⟨k,hk,rfl⟩
    · rw [put];exact c.ready
    rw [other];exact v.valid _ hk
  ordered := by
    intro j k lt low
    rcases rank c.bound (Nat.lt_trans lt low) with rfl | ⟨a,ha,rfl⟩ <;>
      rcases rank c.bound low with rfl | ⟨b,hb,rfl⟩
    · omega
    · rw [put,other]
      exact c.after _ (by unfold skip at lt;split at lt <;>omega) hb
    · rw [put,other]
      exact c.before _ (by unfold skip at lt;split at lt <;>omega)
    rw [other,other]
    exact v.ordered _ _ (by unfold skip at lt;split at lt <;>split at lt <;>omega) hb

end ViveProofs.Libraries.BTree.Insert.Leaf
