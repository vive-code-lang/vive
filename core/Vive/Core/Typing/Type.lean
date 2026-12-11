-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotType

namespace Vive.Core

/-- Formation of storable types and scoped slots. A nominal name contributes
    its header. Its entire parameter list must be storable even for a phantom. -/
inductive Typing.Formed (lookup : String → Option Record) (params : List String) : Bool → Ty → Prop
  | boolean : Formed lookup params localOK .boolean
  | word : Formed lookup params localOK .word
  | octet : Formed lookup params localOK .octet
  | integer : Formed lookup params localOK (.integer d)
  | fp : Formed lookup params localOK (.fp p)
  | owner : Formed lookup params localOK .owner
  | var : n ∈ params → Formed lookup params localOK (.var n)
  | named : lookup name = some r → args.length = r.params.length → r.isHostView = false →
      (localOK = true → r.vtable = []) → (r.isScoped = true → localOK = true) →
      (∀ t ∈ args, Formed lookup params false t) → Formed lookup params localOK (.named name args)
  | destination : Formed lookup params false elem → Formed lookup params true (.destination elem)
  | destinations : Formed lookup params false elem → Formed lookup params localOK (.destinations elem)
  | array : Formed lookup params false elem → Formed lookup params localOK (.array count elem)
  | arrayPrefix : Formed lookup params false elem → Formed lookup params true (.arrayPrefix count elem)
  | cell : Formed lookup params false elem → Formed lookup params localOK (.cell elem)
  | buf : Formed lookup params false elem → Formed lookup params localOK (.buf elem)
  | slots : Formed lookup params false elem → Formed lookup params localOK (.slots elem)
  | compact : Formed lookup params false elem → Formed lookup params localOK (.compact elem)

namespace Check

private theorem named_iff :
    Typing.Formed lookup params localOK (.named name args) ↔
      ∃ r, lookup name = some r ∧ args.length = r.params.length ∧ r.isHostView = false ∧
        (localOK = true → r.vtable = []) ∧ (r.isScoped = true → localOK = true) ∧
        ∀ t ∈ args, Typing.Formed lookup params false t := by
  constructor
  · intro h; cases h; exact ⟨_,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  · rintro ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩; exact .named h₁ h₂ h₃ h₄ h₅ h₆

/-- Exact for any lookup implementation, including the index used during admission. -/
theorem validType_iff (record : String → Result Record) (params : List String) (localOK : Bool) (ty : Ty) :
    validType record params localOK ty = .ok () ↔ Typing.Formed (fun n => (record n).toOption) params localOK ty := by
  induction ty using Ty.rec (motive_2 := fun args =>
    validTypeArgs record params args = .ok () ↔ ∀ t ∈ args, Typing.Formed (fun n => (record n).toOption) params false t)
      generalizing localOK
  case nil => simp [validTypeArgs, pure, Except.pure]
  case cons t ts first rest =>
    rw [validTypeArgs, List.forall_mem_cons, ← first, ← rest]
    cases validType record params false t <;> simp [bind,Except.bind]
  case named n args ih =>
    rw [validType, named_iff, ← ih]
    cases h : record n with
    | error e => simp [h,bind,Except.bind,Except.toOption]
    | ok r =>
      simp [h,bind,Except.bind,Except.toOption,pure,Except.pure,throw]
      repeat (first | split | simp_all)
  case var n =>
    constructor
    · intro h
      apply Typing.Formed.var
      apply Decidable.byContradiction; intro bad
      simp [validType,bad,throw] at h
    · intro h; cases h; simp_all [validType,pure,Except.pure]
  case destination elem ih | arrayPrefix _ elem ih =>
    cases localOK with
    | false => simp [validType,throw]; intro h; cases h
    | true =>
      rw [validType,if_pos rfl,ih false]
      exact ⟨fun h => by constructor; exact h,fun h => by cases h; assumption⟩
  all_goals rw [validType]
  all_goals first
    | exact ⟨fun _ => by constructor, fun _ => rfl⟩
    | simp [throw]; intro h; cases h
    | rename_i ih
      rw [ih false]
      exact ⟨fun h => by constructor; exact h, fun h => by cases h; assumption⟩

theorem validTy_iff (p : Program) :
    validTy p params localOK ty = .ok () ↔ Typing.Formed (findDecl? p.records Record.name) params localOK ty := by
  rw [validTy, validType_iff]
  have found : (fun n => (findRecord p n).toOption) = findDecl? p.records Record.name := by
    funext n
    unfold findRecord
    cases findDecl? p.records Record.name n <;> rfl
  rw [found]

end Check
end Vive.Core
