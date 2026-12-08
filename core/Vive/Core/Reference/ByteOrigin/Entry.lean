-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Bodies

namespace Vive.Core.Reference.ByteOrigin
variable [Measure] {p : Checked} {q : CheckedProc} {args : Slots} {i : Nat}

private theorem input (size : args.size = q.decl.args.length)
    (used : q.decl.locals.all (initialMatches p)) :
    Knows p q (selected p q) (scope p q args live current) (inputs q) (entrySlots q args) := by
  intro i member v read
  by_cases param : i < q.decl.args.length
  · have slot : (entrySlots q args)[i]! = args[i]! := by
      simp only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (size ▸ param)]
    rw [slot] at read
    exact ⟨.arg i,by simp [inputs,param],Derived.sized read _⟩
  have room : i < q.decl.slots.length := List.mem_range.mp (List.mem_filter.mp member).1
  have local_ : i-args.size < q.decl.locals.length := by simp [Proc.slots] at room; omega
  let slot := q.decl.locals[i-args.size]
  have where_ : q.decl.slots[i]! = slot := by
    rw [getElem!_pos q.decl.slots i room]
    simp [Proc.slots,List.getElem_append,slot,param,size]
  have value : (entrySlots q args)[i]! = (slot.byteSource.bind (initialView args)).map Value.byteView := by
    rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_right (by omega),Array.getElem?_map,List.getElem?_toArray,
      getElem?_pos q.decl.locals _ local_]; rfl
  rw [value] at read
  have valid : initialMatches p slot := List.all_eq_true.mp used _ (List.getElem_mem local_)
  obtain ⟨allowed, normal⟩ := Bool.and_eq_true_iff.mp valid
  simp only [inputs,param,if_false,where_]
  obtain ⟨stored,assigned,seen⟩ := read
  cases source : slot.byteSource with
  | none => simp [source] at assigned
  | some origin =>
    have one : stride p q i = 1 := stride_one (by simpa [where_,source] using normal)
    simp only [span, one, extent_one]
    cases origin with
    | literal b =>
      simp [source,initialView] at assigned
      cases assigned; cases seen
      simp [literalMatches,source] at allowed
      obtain ⟨bytes,at_,eq⟩ := allowed
      exact ⟨.literal,by simp,_,_,rfl,at_,by simp [eq]⟩
    | input j =>
      simp only [source] at assigned
      change (initialView args (.input j)).map _ = some stored at assigned
      simp only [initialView] at assigned
      split at assigned
      · rename_i view at_
        cases assigned; cases seen
        refine ⟨.arg j,by simp,⟨_,Present.here ?_,Within.unscaled _ p q j⟩⟩
        simpa only [CallInventory.value_eq_join] using at_
      · contradiction

theorem Body.enter (body : Body p q) (size : args.size = q.decl.args.length) : StoredAt p q args 0 (entrySlots q args) :=
  (input size body.2.1).widen body.2.2.1

end Vive.Core.Reference.ByteOrigin
