-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Ends
import Vive.Core.Reference.Library.WordDeque.Scalar

/-! Physical runs are contiguous windows of the logical ring. The first
    ends at the tail or at the end of the backing, and the second
    holds precisely the remaining items starting at slot zero. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Runs
open Adapter

structure Run where
  base : Nat
  first : Nat
  count : Nat
def Run.token (w : Run) := Value.record [.word w.first.toUInt64,.word w.count.toUInt64]
def Run.items (w : Run) (v : Ring α) := (v.items.drop w.base).take w.count
structure Run.Valid (w : Run) (v : Ring α) : Prop where
  logical : w.base+w.count ≤ v.len
  backing : w.first+w.count ≤ v.cap
  contiguous : ∀ i < w.count, v.pos (w.base+i)=w.first+i

def space (v : Ring α) := v.cap-v.head
def high (v : Ring α) := min v.len (space v)
def low (v : Ring α) := v.len-high v
def first (v : Ring α) : Run := ⟨0,v.head,high v⟩
def second (v : Ring α) : Run := ⟨high v,0,low v⟩

variable {v : Ring α}
theorem split (h : v.Valid) : (first v).Valid v ∧ (second v).Valid v ∧ low v ≤ v.head := by
  have bound := h.bound
  have head : v.head ≤ v.cap := by rcases h.head with e|⟨e,_⟩ <;> omega
  have count := Nat.min_le_left v.len (v.cap-v.head)
  have end_ := Nat.min_le_right v.len (v.cap-v.head)
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> simp only [first,second,low,high,space,Ring.pos,Cycle.after]
  · omega
  · omega
  · intro i hi; split <;> omega
  · omega
  · omega
  · intro i hi; split <;> omega
  · omega

theorem partition (v : Ring α) : (first v).items v ++ (second v).items v = v.items := by
  have n : low v = (v.items.drop (high v)).length := by simp [low,Ring.len]
  simp only [Run.items,first,second,List.drop_zero,n,List.take_length,List.take_append_drop]

theorem Run.Valid.view {w : Run} (h : w.Valid v) : (w.items v).length=w.count := by
  have n := h.logical; unfold Ring.len at n
  simp only [Run.items,List.length_take,List.length_drop]; omega

def spec (r : Request α) : Call :=
  let v := r.deq
  ⟨#[some v.view,none,none],r.mem,r.policy,0,true,#[some v.view,some (first v).token,some (second v).token],r.mem⟩

structure Input (α : Type := UInt64) [Resident α] extends WordDeque.Request α where
  w : Run
  inside : w.Valid deq
def Input.of (r : Request α) (w : Run) (inside : w.Valid r.deq) : Input α := ⟨r,w,inside⟩
def Input.parts (r : Request α) : Input α × Input α :=
  let h := split r.valid
  (of r _ h.1,of r _ h.2.1)

namespace Input
def index (r : Input α) := r.w.base+r.a.toNat
def validIndex (r : Input α) := decide (r.a.toNat<r.w.count)
theorem within {r : Input α} (h : r.validIndex) : r.index<r.deq.len := by
  have := r.inside.logical; have lt := of_decide_eq_true h; unfold index; omega
def found (r : Input α) := (r.w.items r.deq)[r.a.toNat]?
theorem exact {r : Input α} : r.found=if r.validIndex then some (r.deq.get r.index) else none := by
  unfold found
  by_cases h : r.a.toNat<r.w.count
  · have lt := within (r:=r) (decide_eq_true h)
    simp [validIndex,Run.items,List.getElem?_take,List.getElem?_drop,h,index]
    exact Ring.get_eq lt
  · simp [validIndex,Run.items,List.getElem?_take,h]
def length (r : Input α) : Call :=
  ⟨#[some r.deq.view,some r.w.token,none],r.mem,r.policy,0,true,#[some r.deq.view,some r.w.token,word r.w.count.toUInt64],r.mem⟩
def get (r : Input α) : Call :=
  let ans := r.found
  ⟨#[some r.deq.view,some r.w.token,word r.a,none],r.mem,r.policy,0,ans.isSome,
    #[some r.deq.view,some r.w.token,word r.a,ans.map (Value.reference ∘ Resident.value)],r.mem⟩
end Input
end Runs

end Vive.Core.Reference.Library.WordDeque
