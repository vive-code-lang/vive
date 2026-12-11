-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis.Indexed

/-- Test each entry, passing its zero-based position first as in `List.mapIdx`. -/
abbrev all (items : List α) (p : Nat → α → Bool) :=
  items.zipIdx.all fun (x,i) => p i x

@[specialize] private def test (p : Nat → α → Bool) : List α → Nat → Bool
  | [],_ => true
  | x :: xs,i => p i x && test p xs (i+1)

@[inline] private def allDirect (items : List α) (p : Nat → α → Bool) := test p items 0

@[csimp] private theorem all_eq : @all = @allDirect := by
  funext α items p
  have go (xs : List α) (i : Nat) :
      (xs.zipIdx i).all (fun (x,j) => p j x) = test p xs i := by
    induction xs generalizing i <;> simp [test, *]
  exact go items 0

variable {α : Type u} {β : Type v}

/-- Select entries in declaration order. -/
abbrev filterMap (xs : List α) (f : Nat → α → Option β) :=
  xs.zipIdx.filterMap fun (x,i) => f i x

/-- Select entries in reverse order, retaining their original indices. -/
abbrev filterMapRev (xs : List α) (f : Nat → α → Option β) :=
  xs.zipIdx.reverse.filterMap fun (x,i) => f i x

@[specialize] private def collect (f : Nat → α → Option β) : List α → Nat → List β → List β
  | [], _, out => out
  | x :: xs, i, out =>
    collect f xs (i+1) (match f i x with | none => out | some y => y :: out)

private theorem collect_eq (f : Nat → α → Option β) (xs : List α) (i : Nat) (out : List β) :
    collect f xs i out = (xs.zipIdx i).reverse.filterMap (fun (x,j) => f j x) ++ out := by
  induction xs generalizing i out with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,ih,List.zipIdx_cons,List.reverse_cons,List.filterMap_append,List.append_assoc]
    cases h : f i x <;> simp [h]

@[inline] private def backward (xs : List α) (f : Nat → α → Option β) := collect f xs 0 []

@[inline] private def forward (xs : List α) (f : Nat → α → Option β) := (backward xs f).reverse

@[csimp] private theorem backward_eq : @filterMapRev.{u,v} = @backward.{u,v} := by
  funext α β xs f
  simp only [filterMapRev,backward,collect_eq,List.append_nil]

@[csimp] private theorem forward_eq : @filterMap.{u,v} = @forward.{u,v} := by
  funext α β xs f
  simp [filterMap,forward,backward,collect_eq,List.filterMap_reverse]

end Vive.Analysis.Indexed
