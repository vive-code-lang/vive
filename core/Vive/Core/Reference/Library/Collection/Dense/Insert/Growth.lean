-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Reader
import Vive.Core.Reference.Library.Call
import Vive.Core.Reference.Library.WordVector.Capacity.Growth

/-! A single offer grows a full vector geometrically. An invalid index
    or unrepresentable doubled capacity requires no allocation. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine
open WordVector.Capacity (growth fits)

structure Room where
  ok : Bool
  cap : Nat
  mem : Memory

def ticket (r : Request) := Reference.request r.policy r.mem (growth r.cap-r.cap)
def room (r : Request) : Room :=
  if r.items.size < r.cap then ⟨true,r.cap,r.mem⟩
  else if fits r.cap then
    let (ok,m) := ticket r
    ⟨ok,if ok then growth r.cap else r.cap,m⟩
  else ⟨false,r.cap,r.mem⟩

theorem sufficient (r : Request) (yes : (room r).ok) :
    r.items.size < (room r).cap ∧ (room r).cap < 2^64 := by
  by_cases spare : r.items.size < r.cap
  · simp [room,spare,r.fit]
  by_cases fit : fits r.cap
  · generalize award : ticket r = res
    obtain ⟨ok,m⟩ := res
    simp only [room,spare,fit,↓reduceIte,award] at yes ⊢
    rw [if_pos yes]
    exact ⟨Nat.lt_of_le_of_lt r.valid (WordVector.Capacity.larger _),of_decide_eq_true fit⟩
  · simp [room,spare,fit] at yes

theorem refusal (r : Request) (no : ¬ (room r).ok) : (room r).cap = r.cap := by
  unfold room at no ⊢
  split <;> rename_i h
  · rfl
  · split <;> rename_i fit
    · cases award : ticket r with
      | mk ok m =>
        simp only [h,fit,award,↓reduceIte] at no
        exact if_neg no
    · rfl

def ordinary (indexed : Bool) (r : Request) : Adapter.Call :=
  let index := if indexed then some r.index else none
  let i := if indexed then r.index.toNat else r.items.size
  let before := slots r.cap r.items index (some r.item)
  let space := if i ≤ r.items.size then room r else ⟨false,r.cap,r.mem⟩
  let after := if space.ok then slots space.cap (insertAt r.items i r.item) index none else before
  ⟨before,r.mem,r.policy,if space.ok then r.items.size-i else 0,space.ok,after,space.mem⟩
end Vive.Core.Reference.Library.Collection.Dense.Insert
