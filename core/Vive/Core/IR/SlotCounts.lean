-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Vive.Core.DeferredIndex
import Vive.Core.IR.Operands

namespace Vive.Core

/-- Count all actuals of a call, including those passed by value. -/
def slotCounts (indices : List Nat) (capacity := 8) : Std.HashMap Nat Nat :=
  indices.foldl (fun table i => table.alter i fun n => some (n.getD 0 + 1))
    (.emptyWithCapacity capacity)

theorem slotCounts_eq (indices : List Nat) (i capacity : Nat) :
    (slotCounts indices capacity).getD i 0 = indices.count i := by
  rw [slotCounts,List.foldl_eq_foldr_reverse,← List.count_reverse]
  generalize indices.reverse = xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldr_cons]
    by_cases same : j = i
    · subst j
      simp [← Std.HashMap.getD_eq_getD_getElem?,ih]
    · simp [Std.HashMap.getD_alter,same,ih]

/-- A call may pass the same actual in several positions. Value arguments
    still contribute to the count even if they need no alias checks. -/
abbrev withRepeatedSlots (_values : Nat) (args : List Nat) (visit : (Nat → Bool) → α) : α :=
  visit (repeatedSlots args)

/-- Share the counts for a wide call, building them only on the first query. -/
@[inline] private def indexedRepeats (values : Nat) (args : List Nat) (visit : (Nat → Bool) → α) :=
  if args.length - values ≤ 64 then visit (repeatedSlots args) else
    let counts := deferredIndex fun _ => slotCounts args
    visit fun i => counts.get.getD i 0 > 1

@[csimp] private theorem withRepeatedSlots_eq : @withRepeatedSlots = @indexedRepeats := by
  funext α values args visit
  unfold indexedRepeats
  split
  · rfl
  · apply congrArg visit
    funext i
    simp [repeatedSlots,deferredIndex,Thunk.get,slotCounts_eq]

end Vive.Core
