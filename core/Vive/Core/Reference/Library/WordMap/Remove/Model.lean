-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Repair
import Vive.Core.Reference.Library.WordMap.Probe
import Vive.Core.Reference.Library.Adapter.Proof

/-! S-LIBRARY-033/043. Removal returns the stored pair or refuses
    on a miss. The replacement owner denotes the same map minus the query. -/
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

def args (read : Pair → Value) (t : Table) (k : UInt64) : Slots :=
  #[some (t.owner read),some (.reference (.word k)),none,none]

def output (read : Pair → Value) (t : Table) (k : UInt64) : Slots :=
  let v := t.get k
  #[some ((result t k).owner read),some (.reference (.word k)),v.map (fun _ => .word k),v.map (fun n => read ⟨k,n⟩)]

end Remove

end Vive.Core.Reference.Library.WordMap
