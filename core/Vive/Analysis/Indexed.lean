-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Select entries in declaration or cleanup order without first
    building a list of every entry and its index. -/
namespace Vive.Analysis.Indexed

variable {α : Type u} {β : Type v}

abbrev filterMap (xs : List α) (f : α × Nat → Option β) := xs.zipIdx.filterMap f

abbrev filterMapRev (xs : List α) (f : α × Nat → Option β) := xs.zipIdx.reverse.filterMap f

@[specialize] private def collect (f : α × Nat → Option β) : List α → Nat → List β → List β
  | [], _, out => out
  | x :: xs, i, out =>
    collect f xs (i+1) (match f (x,i) with | none => out | some y => y :: out)

private theorem collect_eq (f : α × Nat → Option β) (xs : List α) (i : Nat) (out : List β) :
    collect f xs i out = (xs.zipIdx i).reverse.filterMap f ++ out := by
  induction xs generalizing i out with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,ih,List.zipIdx_cons,List.reverse_cons,List.filterMap_append,List.append_assoc]
    cases h : f (x,i) <;> simp [h]

@[inline] private def backward (xs : List α) (f : α × Nat → Option β) := collect f xs 0 []

@[inline] private def forward (xs : List α) (f : α × Nat → Option β) := (backward xs f).reverse

@[csimp] private theorem backward_eq : @filterMapRev.{u,v} = @backward.{u,v} := by
  funext α β xs f
  simp only [filterMapRev,backward,collect_eq,List.append_nil]

@[csimp] private theorem forward_eq : @filterMap.{u,v} = @forward.{u,v} := by
  funext α β xs f
  simp [filterMap,forward,backward,collect_eq,List.filterMap_reverse]

end Vive.Analysis.Indexed
