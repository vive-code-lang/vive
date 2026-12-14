-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis.Indexed

variable {α : Type u} {β : Type v}

/-- Test each array entry with its zero-based index, stopping at the first false result. -/
abbrev allArray (items : Array α) (p : Nat → α → Bool) :=
  items.toList.zipIdx.all fun (x,i) => p i x

theorem allArray_at {items : Array α} {p : Nat → α → Bool} {x : α} {i : Nat}
    (all : allArray items p) (read : items[i]? = some x) : p i x :=
  List.all_eq_true.mp all (x,i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using read))

@[inline] private def testArray (items : Array α) (p : Nat → α → Bool) :=
  items.size.all fun i h => p i items[i]

@[csimp] private theorem allArray_eq : @allArray = @testArray := by
  funext α items p
  have pairs : items.toList.zipIdx =
      (List.finRange items.size).map fun ⟨i,h⟩ => (items[i],i) := by
    refine List.ext_getElem (by simp) ?_
    intro i a b
    simp [List.getElem_zipIdx,List.finRange]
  rw [allArray,pairs,List.all_map,testArray,Nat.all_eq_finRange_all]
  rfl

/-- Whether any indexed entry passes the test. -/
abbrev anyArray (items : Array α) (p : Nat → α → Bool) :=
  items.zipIdx.any fun (x,i) => p i x

@[inline] private def hasEntry (items : Array α) (p : Nat → α → Bool) :=
  !allArray items (fun i x => !p i x)

@[csimp] private theorem anyArray_eq : @anyArray = @hasEntry := by
  funext α items p
  rw [anyArray,←Array.any_toList,Array.toList_zipIdx,List.any_eq_not_all_not]
  rfl

/-- Concatenate the results in source order, passing each array index first. -/
abbrev flatMapArray (items : Array α) (f : Nat → α → List β) : List β :=
  items.toList.zipIdx.flatMap fun (x,i) => f i x

/-- Walk backwards so a selected value can go straight onto the result. -/
@[specialize] private def prepend (items : Array α) (add : Nat → α → List β → List β) :
    (n : Nat) → n ≤ items.size → List β → List β
  | 0, _, tail => tail
  | i+1, h, tail => prepend items add i (by omega) (add i items[i] tail)

private theorem prepend_eq (items : Array α) (add : Nat → α → List β → List β)
    (n : Nat) (h : n ≤ items.size) (tail : List β) :
    prepend items add n h tail = (items.toList.take n).zipIdx.foldr (fun (x,i) ys => add i x ys) tail := by
  induction n generalizing tail with
  | zero => rfl
  | succ i ih =>
    have inside : i < items.toList.length := by simpa using h
    rw [prepend,ih,List.take_succ_eq_append_getElem inside,List.zipIdx_append,List.foldr_append]
    simp [Nat.min_eq_left (Nat.le_of_lt inside)]

@[inline] private def flatMapDirect (items : Array α) (f : Nat → α → List β) :=
  prepend items (fun i x ys => f i x ++ ys) items.size (Nat.le_refl _) []

@[csimp] private theorem flatMapArray_eq : @flatMapArray.{u,v} = @flatMapDirect.{u,v} := by
  funext α β items f
  simp only [flatMapArray,flatMapDirect,prepend_eq,←Array.length_toList,List.take_length]
  generalize items.toList.zipIdx = xs
  induction xs <;> simp_all

section
variable {m : Type v → Type w} [Monad m]

/-- Visit the original array with a zero-based position. Refusal stops
    before the next entry, without first allocating a second array. -/
abbrev foldlArrayM (items : Array α) (start : β) (step : β → Nat → α → m β) :=
  items.toList.zipIdx.foldlM (fun state (x,i) => step state i x) start

@[specialize] private def walkM (items : Array α) (step : β → Nat → α → m β) (i : Nat) (state : β) : m β :=
  if h : i < items.size then do walkM items step (i+1) (← step state i items[i])
  else pure state
termination_by items.size-i

private theorem walkM_eq (items : Array α) (step : β → Nat → α → m β) (i : Nat) (state : β) :
    walkM items step i state = ((items.toList.drop i).zipIdx i).foldlM (fun s (x,j) => step s j x) state := by
  rw [walkM]
  split
  · rename_i live
    rw [List.drop_eq_getElem_cons (by simpa using live),List.zipIdx_cons,List.foldlM_cons]
    congr 1
    funext next
    exact walkM_eq items step (i+1) next
  · have done : items.toList.length ≤ i := by simp; omega
    simp [List.drop_eq_nil_of_le done]
termination_by items.size-i

@[inline] private def foldlDirectM (items : Array α) (start : β) (step : β → Nat → α → m β) :=
  walkM items step 0 start

@[csimp] private theorem foldlArrayM_eq : @foldlArrayM.{u,v,w} = @foldlDirectM.{u,v,w} := by
  funext α β m _ items start step
  simpa [foldlArrayM,foldlDirectM] using (walkM_eq items step 0 start).symm

end

/-- Fold an indexed array without effects. -/
@[inline] abbrev foldlArray (items : Array α) (init : β) (step : β → Nat → α → β) : β :=
  foldlArrayM (m:=Id) items init step

/-- Visit each index below `size` without first allocating an array of indices. -/
abbrev foldlRange (size : Nat) (init : α) (step : α → Nat → α) : α :=
  (Array.range size).foldl step init

theorem foldlRange_list (size : Nat) (init : α) (step : α → Nat → α) :
    foldlRange size init step = (List.range size).foldl step init := by
  rw [foldlRange,←Array.foldl_toList,Array.toList_range]

@[inline] private def foldNat (size : Nat) (init : α) (step : α → Nat → α) : α :=
  size.fold (fun i _ acc => step acc i) init

@[csimp] private theorem foldlRange_eq : @foldlRange.{u} = @foldNat.{u} := by
  funext α size init step
  rw [foldlRange_list]
  unfold foldNat
  induction size with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Nat.fold]

/-- Select entries without first materializing their ordinal pairs. -/
abbrev filterMapArray (items : Array α) (f : Nat → α → Option β) : List β :=
  items.toList.zipIdx.filterMap fun (x,i) => f i x

@[inline] private def collect (items : Array α) (f : Nat → α → Option β) :=
  prepend items (fun i x ys => (f i x).elim ys (· :: ys)) items.size (Nat.le_refl _) []

@[csimp] private theorem filterMapArray_eq : @filterMapArray.{u,v} = @collect.{u,v} := by
  funext α β items f
  simp only [filterMapArray,collect,prepend_eq,←Array.length_toList,List.take_length]
  generalize items.toList.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨x,i⟩ := pair
    cases h : f i x <;> simp [h,ih]

end Vive.Analysis.Indexed
