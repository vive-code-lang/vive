-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.Cleanup

/-- Visit present priorities first, in the requested release order. -/
def prioritize (priority order : List Nat) : List Nat :=
  priority.foldr (fun i xs => if i ∈ xs then i :: xs.erase i else xs) order

theorem prioritize_perm (priority order : List Nat) : (prioritize priority order).Perm order := by
  induction priority with
  | nil => exact List.Perm.refl _
  | cons i rest ih =>
    let xs := prioritize rest order
    change (if i ∈ xs then i :: xs.erase i else xs).Perm order
    split
    next h => exact (List.perm_cons_erase h).symm.trans ih
    next => exact ih

/-- Fault release walks the array backwards. Preserve that order after the registered homes. -/
def orderedSlots (priority : List Nat) (ss : Array (Option α)) : Array (Option α) :=
  if priority.isEmpty then ss else
    let order := prioritize priority (List.range ss.size).reverse
    (order.reverse.map fun i => ss[i]!).toArray

theorem orderedSlots_perm (priority : List Nat) (ss : Array (Option α)) :
    (orderedSlots priority ss).toList.Perm ss.toList := by
  unfold orderedSlots
  split
  · exact List.Perm.refl _
  · have slots : ((List.range ss.size).map fun i => ss[i]!) = ss.toList := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp at hi
        simp [getElem!_pos ss i hi]
    have p := prioritize_perm priority (List.range ss.size).reverse
    have h := ((List.reverse_perm _).trans p).trans (List.reverse_perm _)
    simpa [slots] using h.map (fun i => ss[i]!)

theorem orderedSlots_map_eq (priority : List Nat) {s t : Array (Option α)} {f : Option α → β}
    (eq : s.map f = t.map f) : (orderedSlots priority s).map f = (orderedSlots priority t).map f := by
  have size : s.size = t.size := by simpa using congrArg Array.size eq
  have lookup (slots : Array (Option α)) (i : Nat) : f slots[i]! = ((slots.map f)[i]?).getD (f none) := by
    rw [Array.getElem?_map]
    by_cases h : i < slots.size
    · rw [getElem!_pos slots i h,getElem?_pos slots i h]; rfl
    · rw [getElem!_neg slots i h,getElem?_neg slots i h]; rfl
  unfold orderedSlots
  split
  · exact eq
  · simp only [size,List.map_toArray,List.map_map,Function.comp_def,lookup,eq]

end Vive.Core.Cleanup
