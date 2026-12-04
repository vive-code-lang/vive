-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Values
import ViveProofs.HostEntry.Arguments

/-! Valid host bindings supply canonical integer and Boolean values to their declared formals. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open ViveProofs.HostEntry

theorem input (h : Binding rs ty x start v added) : Denotes ty v := by
  cases h <;> try trivial
  case integer d n valid =>
    intro _
    exact ⟨d.rep.decode n,by simpa [IntDomain.contains] using valid.2,by rw [valid.1]⟩
  case boolean b => cases b <;> first | exact .inl rfl | exact .inr rfl
  case slice => cases ty <;> first | contradiction | trivial

private theorem supplied (h : Arguments rs formals xs start slots added) :
    slots.length = formals.length ∧
      ∀ (i : Nat) s, formals[i]? = some s → ∀ v, slots[i]? = some (some v) → Denotes s.ty v := by
  induction h with
  | nil => simp
  | vacant _ _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    rintro (_|i) s hit v got
    · simp at got
    exact ih.2 i s hit v got
  | live _ head _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    rintro (_|i) s hit v got
    · cases Option.some.inj hit
      cases Option.some.inj (Option.some.inj got)
      exact input head
    exact ih.2 i s hit v got

theorem bound (h : Initial g d xs slots m) : slots.size = d.args.length ∧ Values d.args.toArray slots := by
  obtain ⟨_,args,_⟩ := h
  obtain ⟨len,values⟩ := supplied args
  refine ⟨by simpa using len,?_⟩
  intro i s hit v got
  apply values i s (by simpa using hit) v
  rw [Array.getElem?_toList]
  rw [CallInventory.value_eq_join] at got
  cases atSlot : slots[i]? <;> rw [atSlot] at got
  · contradiction
  exact congrArg some got

end ViveProofs.Execution.Domains
