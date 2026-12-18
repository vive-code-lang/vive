-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot

namespace Vive.Core.Check.Flow

/-- An inferred reference or slice retains its reached lenders. A
    declared window also retains the ancestry promised by its slot. -/
def rebases (s : Slot) :=
  (s.ty.isWindow && s.origins.isSome) || ((s.ty matches .ref _ | .slice _) && !s.live && s.origins.isNone)

theorem rebases_loan (h : rebases s) : s.ty.isLoan := by
  unfold rebases at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have win := (Bool.and_eq_true_iff.mp h).1
    cases shape : s.ty <;> rw [shape] at win <;> first | rfl | contradiction
  · have ref := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    cases shape : s.ty <;> rw [shape] at ref <;> first | rfl | contradiction

/-- Collect the marked descriptors once, without building a list of the
    other frame slots. -/
def namedWindows (slots : Array Slot) := go slots.size []
where
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | i+1, acc =>
      let s := slots[i]!
      go i (if rebases s then i :: acc else acc)

theorem namedWindows_eq (slots : Array Slot) : namedWindows slots =
    (List.range slots.size).filter (fun i => rebases slots[i]!) := by
  have aux (n acc) : namedWindows.go slots n acc =
      (List.range n).filter (fun i => rebases slots[i]!) ++ acc := by
    induction n generalizing acc with
    | zero => rfl
    | succ i ih =>
      rw [namedWindows.go,ih,List.range_succ,List.filter_append,List.append_assoc]
      cases h : rebases slots[i]! <;> simp [h]
  simpa only [namedWindows,List.append_nil] using aux slots.size []

end Vive.Core.Check.Flow
