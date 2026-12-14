-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Intern.Laws
import Vive.Core.Reference.Library.Collection.Dense.Insert.Room

/-! An append reserves the row first. A subsequent map refusal can
    leave the row store with spare capacity. -/
namespace Vive.Core.Reference.Library.WordMap.Intern.Row
open Collection.Dense

structure Input (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] where
  t : Table K
  valid : QueryKey.valid t
  query : K
  rows : Insert.Request
  paired : t.len ≤ rows.items.size

namespace Input
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] (x : Input K)

def key := QueryKey.selected x.t x.query
def resident := x.t.get x.key
def next := x.t.len.toUInt64
def selected := x.resident.getD x.next
def extend := x.t.len == x.rows.items.size
def reserve := !x.resident.isSome && x.extend
def room := if x.reserve then Insert.room x.rows else ⟨true,x.rows.cap,x.rows.mem⟩
def write : Write.Request K :=
  ⟨⟨x.t,x.valid,wordValue,x.query,x.rows.policy,x.room.mem⟩,x.next⟩
def ok := x.room.ok && x.write.allocation.ok
def table := if x.room.ok then x.write.final .copyOrInsert else x.t
def items := if x.reserve && x.ok then x.rows.items.push x.rows.item else x.rows.items
def after := if !x.room.ok then x.room.mem else
  let m := x.write.after .copyOrInsert
  if x.ok && !x.reserve then release x.rows.item m else m

def args := #[some (x.t.owner wordValue),some (KeyForm.stored x.query),
  some (Value.buffer x.rows.cap x.rows.items),some x.rows.item,none]
def result := #[some (x.table.owner wordValue),if x.ok then none else some (KeyForm.stored x.query),
  some (Value.buffer x.room.cap x.items),if x.ok then none else some x.rows.item,
  if x.ok then word x.selected else none]
def spec : Adapter.Call := ⟨x.args,x.rows.mem,x.rows.policy,x.write.units,x.ok,x.result,x.after⟩

theorem order (seen : Order x.t keys) :
    Order x.table (if x.ok && !x.resident.isSome then keys.push x.key else keys) := by
  unfold table ok
  split
  · rename_i yes
    simp only [yes,Bool.true_and]
    exact records x.write ⟨rfl,rfl⟩ seen
  · rename_i no
    simp only [Bool.eq_false_iff.mpr no,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact seen

theorem refusal (no : ¬ x.ok) : x.table=x.t ∧ x.items=x.rows.items := by
  refine ⟨?_,by simp [items,no]⟩
  unfold table
  split
  · rename_i room
    exact x.write.denied _ (by simpa [ok,room] using no)
  · rfl

theorem indexed (seen : Order x.t keys) (yes : x.ok) :
    x.table.get x.key=some x.selected ∧ x.selected.toNat<x.items.size := by
  obtain ⟨space,granted⟩ := Bool.and_eq_true_iff.mp yes
  have hit : x.table.get x.key=some x.selected := by
    rw [table,if_pos space]
    exact (returns x.write ⟨rfl,rfl⟩ granted).1
  have post := x.order seen
  have lt := (Array.getElem?_eq_some_iff.mp ((post.lookup _ _).mp hit)).1
  refine ⟨hit,?_⟩
  have count := seen.count
  have enough := x.paired
  unfold items reserve extend
  cases h : x.resident.isSome
  · simp only [yes,Bool.and_true,Bool.not_false,Bool.true_and,↓reduceIte,Array.size_push] at lt ⊢
    split <;>simp_all <;>omega
  · simp [yes,h] at lt ⊢
    omega

end Input
end Vive.Core.Reference.Library.WordMap.Intern.Row
