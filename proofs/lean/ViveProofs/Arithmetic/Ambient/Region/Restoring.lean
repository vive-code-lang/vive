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

theorem restored_last {dest : Nat} :
    restored s (xs ++ [dest]) (reply (s := s) xs val) = s.set! dest val := by
  have kept : restoreArgs s xs (reply (s := s) xs val) = s := by
    apply Range.restore_eq rfl (fun _ _ _ => rfl)
    intro i j inside last
    obtain ⟨prior,hit⟩ := List.getElem?_eq_some_iff.mp last.1
    simp [reply,List.getElem?_append,prior,hit,getElem!_pos s i inside,getElem?_pos s i inside]
  rw [restored,Range.restore_moved,restoreArgs,List.zipIdx_append,List.foldl_append,Nat.zero_add]
  change (restoreArgs s xs (reply xs val)).set! dest (reply (s := s) xs val)[xs.length]! = _
  rw [kept]
  simp [reply]

end ViveProofs.Arithmetic.Ambient.Region
