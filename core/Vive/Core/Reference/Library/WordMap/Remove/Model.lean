-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Repair
import Vive.Core.Reference.Library.WordMap.Query

/-! S-LIBRARY-033/043. Removal returns the stored pair or a tagged
    miss. The replacement owner denotes the same map minus the query. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

def result (t : Table) (k : UInt64) :=
  if (t.get k).isSome then (erased t (t.cursor k)).table else t

structure Guarantee (t : Table) (k : UInt64) : Prop where
  valid : (result t k).Valid
  width : (result t k).width = t.width
  count : (result t k).len + (if (t.get k).isSome then 1 else 0) = t.len
  lookup : ∀ j, (result t k).get j = if j = k then none else t.get j
  miss : t.get k = none → result t k = t

theorem guarantee {t : Table} (v : t.Valid) (k : UInt64) : Guarantee t k := by
  cases h : t.get k with
  | none =>
    have eq : result t k = t := by simp [result,h]
    refine ⟨by rw [eq]; exact v,by rw [eq],by simp [eq,h],?_,fun _ => eq⟩
    intro j
    rw [eq]
    split <;> simp_all
  | some w =>
    have slot : t.at? (t.cursor k) = some ⟨k,w⟩ := by rw [v.terminal,h]; rfl
    have done := corrected v slot
    have eq : result t k = (erased t (t.cursor k)).table := by simp [result,h]
    refine ⟨eq.symm ▸ done.valid,eq.symm ▸ done.layout,?_,?_,by simp [h]⟩
    · rw [eq,h,done.count]; exact Table.erase_len slot
    · intro j; rw [eq,done.lookup,v.unique.removed slot]

inductive Operation where | remove | removeEntry | takeEntry
  deriving DecidableEq, Repr
def Operation.name : Operation → String
  | .remove => "remove" | .removeEntry => "remove_entry" | .takeEntry => "take_entry"
def Operation.all : List Operation := [.remove,.removeEntry,.takeEntry]
def Operation.pair (q : Operation) := q != .remove

def args (q : Operation) (t : Table) (k : UInt64) :=
  if q.pair then #[some t.owner,word k,none,none,none] else #[some t.owner,word k,none,none]

def output (q : Operation) (t : Table) (k : UInt64) :=
  let map := some (result t k).owner
  let v := t.get k
  let tag := word (if v.isSome then 0 else 1)
  let stored := word (if v.isSome then k else 0)
  if q.pair then #[map,word k,tag,stored,word (v.getD 0)] else #[map,word k,tag,word (v.getD 0)]

end Remove

end Vive.Core.Reference.Library.WordMap
