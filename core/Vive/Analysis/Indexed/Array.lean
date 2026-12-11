-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis.Indexed

variable {α : Type u} {β : Type v}

/-- Concatenate the results in source order, passing each array index first. -/
abbrev flatMapArray (items : Array α) (f : Nat → α → List β) : List β :=
  items.toList.zipIdx.flatMap fun (x,i) => f i x

@[specialize] private def prepend (items : Array α) (f : Nat → α → List β) :
    (n : Nat) → n ≤ items.size → List β → List β
  | 0, _, tail => tail
  | i+1, h, tail => prepend items f i (by omega) (f i items[i] ++ tail)

private theorem prepend_eq (items : Array α) (f : Nat → α → List β)
    (n : Nat) (h : n ≤ items.size) (tail : List β) :
    prepend items f n h tail = ((items.toList.take n).zipIdx.flatMap fun (x,i) => f i x) ++ tail := by
  induction n generalizing tail with
  | zero => rfl
  | succ i ih =>
    have inside : i < items.toList.length := by simpa using h
    rw [prepend,ih,List.take_succ_eq_append_getElem inside,List.zipIdx_append,List.flatMap_append]
    simp [List.append_assoc,Nat.min_eq_left (Nat.le_of_lt inside)]

@[inline] private def flatMapDirect (items : Array α) (f : Nat → α → List β) :=
  prepend items f items.size (Nat.le_refl _) []

@[csimp] private theorem flatMapArray_eq : @flatMapArray.{u,v} = @flatMapDirect.{u,v} := by
  funext α β items f
  simp [flatMapArray,flatMapDirect,prepend_eq]

end Vive.Analysis.Indexed
