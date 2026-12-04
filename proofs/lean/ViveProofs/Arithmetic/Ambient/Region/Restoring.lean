-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.SlotTransfer

/-!
# One output slot after a positional call

When the callee preserves its input prefix and supplies the
last formal, the move and restoration in the caller amount
to updating the slot of that last actual. This holds even if
an input slot occurs more than once in the argument list.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open SlotTransfer (restored)
variable {s : Slots} (xs : List Nat) (val : Option Value)

abbrev reply := (xs.map (s[·]!) ++ [val]).toArray

theorem restored_last {dest : Nat} (room : dest < s.size) :
    restored s (xs ++ [dest]) (reply (s := s) xs val) = s.set! dest val := by
  have len : (restored s (xs ++ [dest]) (reply (s := s) xs val)).size = s.size := by
    simp [restored,moveArgs_size,restoreArgs_size]
  apply Array.ext_getElem?
  intro i
  by_cases hit : i = dest
  · subst i
    unfold restored
    rw [Range.restore_last_actual _ _ _ _ _ (by simpa [moveArgs_size] using room) (by simp)]
    simp [reply,room]
  have different : (s.set! dest val)[i]? = s[i]? := by simp [Ne.symm hit]
  rw [different]
  by_cases used : i ∈ xs ++ [dest]
  · by_cases ok : i < s.size
    · obtain ⟨j,which,h⟩ := SlotTransfer.received (out := reply (s := s) xs val) used ok
      have total := (List.getElem?_eq_some_iff.mp which).1
      simp only [List.length_append,List.length_singleton] at total
      have prior : j < xs.length := by
        by_cases prev : j < xs.length
        · exact prev
        have eq : j = xs.length := by omega
        simp [eq] at which
        exact (hit which.symm).elim
      rw [List.getElem?_append_left prior] at which
      rw [h (by simpa [reply] using total)]
      simp [prior] at which
      simp [reply,List.getElem?_append,prior,which,getElem!_pos s i ok,getElem?_pos s i ok]
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  · exact SlotTransfer.outside used

end ViveProofs.Arithmetic.Ambient.Region
