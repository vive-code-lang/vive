-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame

/-! Transfer facts along the same positions as the values they describe. -/
namespace Vive.Core.Reference

/-- Both arrays have the same width. Paired reads satisfy `rel`, including
    the model's default values past the end of the arrays. -/
structure SlotRelation [Inhabited α] [Inhabited β] (rel : α → β → Prop)
    (xs : Array α) (ys : Array β) : Prop where
  size : xs.size = ys.size
  slot : ∀ i : Nat, rel xs[i]! ys[i]!

namespace SlotRelation

variable [Inhabited α] [Inhabited β] {rel : α → β → Prop} {a b : Array α} {s t : Array β}

private theorem missing (h : SlotRelation rel a s) : rel default default := by
  have hit := h.slot a.size
  rw [getElem!_neg a _ (by omega),getElem!_neg s _ (by simp [h.size])] at hit
  exact hit

/-- Checking the declared positions suffices if default reads also agree. -/
theorem ofWidth (left : a.size = n) (right : s.size = n)
    (past : rel default default) (inside : ∀ i : Nat, i < n → rel a[i]! s[i]!) :
    SlotRelation rel a s := by
  refine ⟨left.trans right.symm,fun i => ?_⟩
  by_cases h : i < n
  · exact inside i h
  · rw [getElem!_neg a i (left.symm ▸ h),getElem!_neg s i (right.symm ▸ h)]
    exact past

theorem put (h : SlotRelation rel a s) (i : Nat) (ok : rel cell value) :
    SlotRelation rel (a.set! i cell) (s.set! i value) := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds,h.size], fun j => ?_⟩
  have old := h.slot j
  simp only [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds,h.size] at old ⊢
  split <;> try exact old
  split <;> first | exact ok | exact h.missing

theorem replace (h : SlotRelation rel a s) (i : Nat) (ok : rel a[i]! value) :
    SlotRelation rel a (s.set! i value) := by
  have keep : a.set! i a[i]! = a := by
    by_cases fit : i < a.size <;> simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,getElem!_pos,fit]
  simpa only [keep] using h.put i ok

theorem gather (h : SlotRelation rel a s) (ids : List Nat) :
    SlotRelation rel (gatherArgs a ids) (gatherArgs s ids) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [gatherArgs,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map]
  cases ids[j]? with
  | none => exact h.missing
  | some i => simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i

theorem clear (h : SlotRelation rel a s) (ids : List Nat) (vacant : α) (empty : β) (ok : rel vacant empty) :
    SlotRelation rel (ids.foldl (fun row i => row.set! i vacant) a) (ids.foldl (fun row i => row.set! i empty) s) := by
  induction ids generalizing a s with
  | nil => exact h
  | cons i ids ih => exact ih (h.put i ok)

/-- Place corresponding members in the same destination order,
    transforming both the member facts and the carried values. -/
theorem unpack {fact : γ → α} {value : δ → β} (h : SlotRelation rel a s)
    (dst : List Nat) {fs : List γ} {vs : List δ} (size : fs.length = vs.length)
    (each : ∀ f v, (f,v) ∈ fs.zip vs → rel (fact f) (value v)) :
    SlotRelation rel ((dst.zip fs).foldl (fun r (i,f) => r.set! i (fact f)) a)
      ((dst.zip vs).foldl (fun r (i,v) => r.set! i (value v)) s) := by
  induction dst generalizing a s fs vs with
  | nil => exact h
  | cons i dst ih =>
    cases fs <;> cases vs <;> first | exact h | contradiction | skip
    exact ih (h.put i (each _ _ (.head _))) (Nat.succ.inj size) (fun f v hit => each f v (.tail _ hit))

theorem restoreWith {fact : Nat → α} {value : Nat → β} (h : SlotRelation rel a s)
    (ids : List Nat) (out : ∀ j, rel (fact j) (value j)) :
    SlotRelation rel (ids.zipIdx.foldl (fun r (i,j) => r.set! i (fact j)) a)
      (ids.zipIdx.foldl (fun r (i,j) => r.set! i (value j)) s) := by
  generalize ids.zipIdx = writes
  induction writes generalizing a s with
  | nil => exact h
  | cons pair rest ih => exact ih (h.put pair.1 (out pair.2))

theorem restore (h : SlotRelation rel a s) (ids : List Nat) (out : SlotRelation rel b t) :
    SlotRelation rel (restoreArgs a ids b) (restoreArgs s ids t) :=
  h.restoreWith ids out.slot

theorem append (h : SlotRelation rel a s) (k : SlotRelation rel b t) :
    SlotRelation rel (a ++ b) (s ++ t) := by
  refine ⟨by simp [h.size,k.size], fun i => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,h.size]
  split
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using k.slot (i-s.size)

/-- To extend a witnessed frame, relate each declared local to its initializer. -/
theorem enter {holds : α → Option Value → Prop} {args : Slots}
    (h : SlotRelation holds a args) (q : CheckedProc) (fact : Slot → α)
    (ok : ∀ slot ∈ q.decl.locals, holds (fact slot) (initialLocal args slot)) :
    SlotRelation holds (a ++ q.decl.locals.toArray.map fact) (entrySlots q args) := by
  apply h.append
  refine ⟨by simp, fun i => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_map,List.getElem?_toArray]
  cases found : q.decl.locals[i]? with
  | none => exact h.missing
  | some slot => exact ok slot (List.mem_of_getElem? found)

end SlotRelation
end Vive.Core.Reference
