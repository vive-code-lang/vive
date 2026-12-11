-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis.Zipped

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Compare corresponding entries up to the end of the shorter list. -/
abbrev all (xs : List α) (ys : List β) (p : α → β → Bool) :=
  (xs.zip ys).all fun (x,y) => p x y

@[specialize] private def test (p : α → β → Bool) : List α → List β → Bool
  | x :: xs, y :: ys => p x y && test p xs ys
  | _, _ => true

@[inline] private def allDirect (xs : List α) (ys : List β) (p : α → β → Bool) :=
  test p xs ys

@[csimp] private theorem all_eq : @all = @allDirect := by
  funext α β xs ys p
  unfold all allDirect
  induction xs generalizing ys <;> cases ys <;> simp [test, *]

/-- Test the same common prefix without constructing an array of pairs. -/
abbrev allArray (xs : Array α) (ys : Array β) (p : α → β → Bool) :=
  (xs.zip ys).all fun (x,y) => p x y

@[inline] private def testArray (xs : Array α) (ys : Array β) (p : α → β → Bool) :=
  (min xs.size ys.size).all fun i h => p xs[i] ys[i]

@[csimp] private theorem allArray_eq : @allArray = @testArray := by
  funext α β xs ys p
  apply Bool.eq_iff_iff.mpr
  unfold allArray testArray
  rw [Array.all_eq_true,Nat.all_eq_finRange_all,List.all_eq_true]
  simp [Array.getElem_zip,Array.size_zip,List.finRange,List.mem_ofFn]
  exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩

/-- Fold the common prefix, passing the position before the two corresponding entries. -/
abbrev foldlArrayIdx (xs : Array α) (ys : Array β) (init : γ) (step : γ → Nat → α → β → γ) :=
  (xs.zipIdx.zip ys).foldl (fun s ((x,i),y) => step s i x y) init

@[inline] private def walk (xs : Array α) (ys : Array β) (init : γ) (step : γ → Nat → α → β → γ) :=
  (min xs.size ys.size).fold (fun i h s => step s i xs[i] ys[i]) init

@[csimp] private theorem foldlArrayIdx_eq : @foldlArrayIdx = @walk := by
  funext α β γ xs ys init step
  have pairs : (xs.zipIdx.zip ys).toList =
      (List.finRange (min xs.size ys.size)).map fun ⟨i,h⟩ => ((xs[i],i),ys[i]) := by
    refine List.ext_getElem (by simp) ?_
    intro i a b
    simp [Array.getElem_zip,List.finRange]
  rw [foldlArrayIdx,←Array.foldl_toList,pairs,List.foldl_map,walk,Nat.fold_eq_finRange_foldl]

/-- Fold corresponding entries without constructing the paired array. -/
abbrev foldlArray (xs : Array α) (ys : Array β) (init : γ) (step : γ → α → β → γ) :=
  (xs.zip ys).foldl (fun s (x,y) => step s x y) init

@[inline] private def foldDirect (xs : Array α) (ys : Array β) (init : γ) (step : γ → α → β → γ) :=
  foldlArrayIdx xs ys init fun s _ x y => step s x y

@[csimp] private theorem foldlArray_eq : @foldlArray = @foldDirect := by
  funext α β γ xs ys init step
  have pairs : xs.zip ys = (xs.zipIdx.zip ys).map (fun ((x,_),y) => (x,y)) := by
    apply Array.ext <;> simp [Array.getElem_zip]
  rw [foldlArray,pairs,Array.foldl_map]
  rfl

end Vive.Analysis.Zipped
