-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot

namespace Vive.Core.Check.Flow

/-- Collect the marked descriptors once, without building a list of the
    other frame slots. -/
def namedWindows (slots : Array Slot) := go slots.size []
where
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | i+1, acc =>
      let s := slots[i]!
      go i (if s.ty.isWindow && s.origins.isSome then i :: acc else acc)

theorem namedWindows_eq (slots : Array Slot) : namedWindows slots =
    (List.range slots.size).filter (fun i => slots[i]!.ty.isWindow && slots[i]!.origins.isSome) := by
  have aux (n acc) : namedWindows.go slots n acc =
      (List.range n).filter (fun i => slots[i]!.ty.isWindow && slots[i]!.origins.isSome) ++ acc := by
    induction n generalizing acc with
    | zero => rfl
    | succ i ih =>
      rw [namedWindows.go,ih,List.range_succ,List.filter_append,List.append_assoc]
      cases h : slots[i]!.ty.isWindow && slots[i]!.origins.isSome <;> simp [h]
  simpa only [namedWindows,List.append_nil] using aux slots.size []

end Vive.Core.Check.Flow
