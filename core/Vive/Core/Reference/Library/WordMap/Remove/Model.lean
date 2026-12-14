-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Repair
import Vive.Core.Reference.Library.WordMap.Probe
import Vive.Core.Reference.Library.Adapter.Proof

/-! S-LIBRARY-033/043. Removal returns the stored pair or refuses
    on a miss. The replacement owner denotes the same map minus the query. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove
variable {K : Type} [KeyForm K] [DecidableEq K]

def result (t : Table K) (k : K) :=
  if (t.get k).isSome then (erased t (t.cursor k)).table else t

structure Guarantee (t : Table K) (k : K) : Prop where
  valid : (result t k).Valid
  width : (result t k).width = t.width
  count : (result t k).len + (if (t.get k).isSome then 1 else 0) = t.len
  lookup : ∀ j, (result t k).get j = if j = k then none else t.get j
  miss : t.get k = none → result t k = t

theorem guarantee {t : Table K} (v : t.Valid) (k : K) : Guarantee t k := by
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

end Remove

end Vive.Core.Reference.Library.WordMap
