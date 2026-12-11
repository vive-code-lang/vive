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

/-- Collect selected entries in their original order without allocating indexed pairs. -/
abbrev filterMap (items : List α) (f : Nat → α → Option β) :=
  items.zipIdx.filterMap fun (x,i) => f i x

@[specialize] private def collect (f : Nat → α → Option β) : List α → Nat → List β → List β
  | [],_,acc => acc.reverse
  | x :: xs,i,acc => collect f xs (i+1) ((f i x).elim acc (· :: acc))

@[inline] private def collectDirect (items : List α) (f : Nat → α → Option β) :=
  collect f items 0 []

@[csimp] private theorem filterMap_eq : @filterMap = @collectDirect := by
  funext α β items f
  have go (xs : List α) (i : Nat) (acc : List β) :
      collect f xs i acc = acc.reverse ++ (xs.zipIdx i).filterMap (fun (x,j) => f j x) := by
    induction xs generalizing i acc with
    | nil => simp [collect]
    | cons x rest ih => cases h : f i x <;> simp [collect,ih,h,List.append_assoc]
  exact (go items 0 []).symm

end Vive.Analysis.Indexed
