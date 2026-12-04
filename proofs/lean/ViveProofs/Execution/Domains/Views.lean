-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.State
import ViveProofs.Execution.Domains.Projection
import Vive.Core.Reference.Typing.Views

/-! Every shared reference and slice is a projection of a typed product or a resident with the declared mathematical value. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (layout resident residentOf elements Fact selected_array base_array)
variable {g : Env}

def Items (rs : List Record) (ty : Ty) : Value → Prop
  | .record xs => ∀ v ∈ xs, Valid rs ty v
  | .buffer _ xs | .slice xs .. => ∀ v ∈ xs, Valid rs ty v
  | .compact _ c => ∀ v ∈ c.pending.toArray, Valid rs ty v
  | .indexed _ xs => ∀ v, some v ∈ xs → Valid rs ty v
  | _ => False

theorem Contents.items (h : Contents rs k v) (type_ : elements t k) : Items rs t v := by
  cases h <;> try contradiction
  case plain h => cases k <;> contradiction
  case product ts vs width pairs =>
    intro x mem
    obtain ⟨i,vi,eq⟩ := List.mem_iff_getElem.mp mem
    have ti : i < ts.length := by omega
    have same : ts[i] = t := beq_iff_eq.mp (List.all_eq_true.mp type_ _ (List.getElem_mem ti))
    exact (Contents.product width pairs).field ((getElem?_pos ts i ti).trans (congrArg some same))
      ((getElem?_pos vs i vi).trans (congrArg some eq))
  all_goals cases beq_iff_eq.mp type_ <;> try assumption
  case cell item => simpa [Items] using item
  case cursor items => exact fun _ hit => items _ (List.mem_append_right _ (by simpa using hit))

private theorem Contents.referenceItems (h : Contents rs k v) (ok : residentOf rs (.data k) t) :
    Items rs t v.referent := by
  have old := h
  cases h
  case plain h => cases k <;> contradiction
  case reference item => exact item.children.items ok
  all_goals exact old.items ok

theorem subarray_item {xs : Array Value} (pos : (xs.toSubarray lo hi)[(i:Nat)]? = some v) : v ∈ xs := by
  by_cases inside : i < (xs.toSubarray lo hi).size
  · rw [getElem?_pos (xs.toSubarray lo hi) i inside] at pos
    cases pos
    have part (sub : Subarray Value) (h : i < sub.size) : sub[i] ∈ sub.array := by
      apply Array.getElem_mem
    simpa only [base_array] using part _ inside
  rw [getElem?_neg (xs.toSubarray lo hi) i inside] at pos
  contradiction

theorem indexed_item {xs : Array (Option Value)} {i : Nat} (read : xs[i]?.join = some v) : some v ∈ xs := by
  cases h : xs[i]? <;> simp [h] at read
  exact read ▸ Array.mem_of_getElem? h

private theorem selected (items : Items rs t v.referent) (read : resident v i = some x) : Valid rs t x := by
  unfold resident at read
  split at read <;> try contradiction
  all_goals first
    | exact items _ (Array.mem_of_getElem? read)
    | exact items _ (List.mem_of_getElem? read)
    | exact items _ (subarray_item read)
    | exact items _ (indexed_item read)

theorem State.borrowCell (h : State g s) (shape : Shape g (.borrowCell dst src idx))
    (run : runOp policy s m (.borrowCell dst src idx) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨t,ty,ok⟩ := Typed.cell_type shape
  rcases FrameOccupancy.Composition.resident_read run with ⟨_,eq⟩ | ⟨_,_,_,live,read,_,eq⟩
  · rw [eq]; exact h.values
  rw [eq]
  apply h.values.put
  rw [ty]
  exact .ref (selected ((h.read (i:=src) (by simp only [liveAt,←CallInventory.value_eq_join,live])).children.referenceItems ok) read)

theorem State.borrow (h : State g s) (shape : Shape g (.borrow dst src path))
    (run : runOp policy s m (.borrow dst src path) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨_,kind,ty⟩ := Option.map_eq_some.mp shape
  obtain ⟨_,read,done⟩ := Result.bind_ok run
  cases done
  apply h.values.put
  rw [←ty]
  exact .ref (h.values.place kind read)

theorem State.openSlice (h : State g s) (shape : Shape g (.openSlice dst src i n))
    (run : runOp policy s m (.openSlice dst src i n) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨t,ty,ok⟩ := Typed.slice_type shape
  obtain ⟨_,held,next⟩ := Result.bind_ok run
  have data := (h.read held).children.referenceItems ok
  dsimp only at next
  split at next <;> try contradiction
  all_goals
    simp only [pure_bind] at next
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    split at done
    · rename_i view project
      cases done
      apply h.values.put
      rw [ty]
      refine .mk True.intro (.slice ?_ view.stop_le_array_size)
      rw [selected_array project,base_array]
      simpa [Items,Value.referent] using data
    · cases done; exact h.values

end ViveProofs.Execution.Domains
