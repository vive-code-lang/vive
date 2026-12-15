-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic

namespace Vive.Analysis.Indexed

/-- Read a declaration by position, sharing one frame across the walk. -/
@[inline] def ordinals (xs : List α) : {slots : Array α // ∀ i : Nat, xs[i]? = slots[i]?} :=
  ⟨xs.toArray, by simp⟩

/-- Walk the original predicate once in index order. The default bounded
    decision rebinds the predicate at every predecessor. -/
@[inline] private def decideFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
  decidable_of_iff (n.all fun i h => decide (p ⟨i, h⟩)) (by
    rw [Nat.all_eq_finRange_all, List.all_eq_true]
    simp [List.finRange, List.mem_ofFn])

@[csimp] private theorem forallFin_eq : @Nat.decidableForallFin = @decideFin := by
  funext n p dec
  exact Subsingleton.elim _ _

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

/-- Accumulate in source order, passing the index before the element. -/
abbrev foldl (items : List α) (init : β) (f : β → Nat → α → β) : β :=
  items.zipIdx.foldl (fun acc (x,i) => f acc i x) init

@[specialize] private def reduce (f : β → Nat → α → β) : List α → Nat → β → β
  | [],_,acc => acc
  | x :: xs,i,acc => reduce f xs (i+1) (f acc i x)

@[inline] private def foldDirect (items : List α) (init : β) (f : β → Nat → α → β) :=
  reduce f items 0 init

@[csimp] private theorem foldl_eq : @foldl.{u,v} = @foldDirect.{u,v} := by
  funext α β items init f
  have go (xs : List α) (i : Nat) (acc : β) :
      (xs.zipIdx i).foldl (fun b (x,j) => f b j x) acc = reduce f xs i acc := by
    induction xs generalizing i acc <;> simp [reduce, *]
  exact go items 0 init

/-- Select entries in declaration order. -/
abbrev filterMap (xs : List α) (f : Nat → α → Option β) :=
  xs.zipIdx.filterMap fun (x,i) => f i x

/-- Select entries in reverse order, retaining their original indices. -/
abbrev filterMapRev (xs : List α) (f : Nat → α → Option β) :=
  xs.zipIdx.reverse.filterMap fun (x,i) => f i x

@[inline] private def backward (xs : List α) (f : Nat → α → Option β) :=
  foldl xs [] fun out i x =>
    match f i x with
    | some y => y :: out
    | none => out

@[inline] private def forward (xs : List α) (f : Nat → α → Option β) := (backward xs f).reverse

@[csimp] private theorem backward_eq : @filterMapRev.{u,v} = @backward.{u,v} := by
  funext α β xs f
  simp only [filterMapRev,backward,foldl,List.filterMap_reverse]
  apply Eq.trans (b := (xs.zipIdx.filterMap fun y => f y.2 y.1).foldl (fun out v => v :: out) [])
  · simp
  rw [List.foldl_filterMap]
  congr 1

@[csimp] private theorem forward_eq : @filterMap.{u,v} = @forward.{u,v} := by
  funext α β xs f
  simp [filterMap,forward,←backward_eq,filterMapRev,List.filterMap_reverse]

end Vive.Analysis.Indexed
