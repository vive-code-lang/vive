-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Values
import Vive.Core.Reference.Typing.Arguments

/-! Formals retain their values on entry. Initialized locals come exclusively from byte descriptors. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open FrameOccupancy.Composition (Shaped layout)
variable {q : CheckedProc} {args : Slots}

theorem Values.enter (old : Values p.records q.decl.args.toArray args) (arity : args.size = q.decl.args.length)
    (sig : Signature (env p q.decl plan)) :
    Values p.records q.decl.slots.toArray (entrySlots q args) := by
  intro i slot formal v got
  by_cases arg : i < q.decl.args.length
  · have lookup : q.decl.args.toArray[i]? = some slot := by simpa [Proc.slots,List.getElem?_append_left arg] using formal
    rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (by rwa [arity]),←CallInventory.value_eq_join] at got
    exact old _ _ lookup _ got
  have hit : q.decl.locals[i - args.size]? = some slot := by
    simpa [Proc.slots,arity,List.getElem?_append_right (Nat.le_of_not_gt arg)] using formal
  rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_right (by omega),Array.getElem?_map,List.getElem?_toArray,hit] at got
  change (slot.byteSource.bind (initialView args)).map Value.byteView = some v at got
  obtain ⟨_,read,_⟩ := Option.map_eq_some.mp got
  cases source : slot.byteSource <;> rw [source] at read
  · contradiction
  rename_i b
  have member : (slot,i) ∈ (env p q.decl plan).slots.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa [env] using formal)
  have info := (sig.2.2.2.2.2.2.2 _ member).2.2.2
  simp only [env,arg,if_false] at info
  have bytes := (info.2 b (by simp [source])).2
  apply Valid.plain
  cases ty : slot.ty <;> rw [ty] at bytes <;> first | contradiction | rfl

theorem Values.formals {d : Proc} (h : Values rs d.slots.toArray slots) : Values rs d.args.toArray slots := by
  intro i slot formal
  have inside : i < d.args.length := by simpa using (Array.getElem?_eq_some_iff.mp formal).1
  exact h _ _ (by simpa [Proc.slots,List.getElem?_append_left inside] using formal)

end ViveProofs.Execution.Domains
