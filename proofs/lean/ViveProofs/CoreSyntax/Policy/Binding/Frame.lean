-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Authority

/-! Interpret the selected cut in the lexical frame. Explicit
    actuals contribute their full list. Omission selects a prefix.
    One child expansion determines both the prepared argument list
    and the physical policy supplied to the solver. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Effects (Permit)
open Vive.Source (Invocation)

inductive Slots (xs : List String) : Nat → List String → Prop where
  | exact_ : Slots xs 0 xs
  | worker (h : Children.Inputs fetch root n xs ys) : Slots xs n ys

theorem Slots.count (h : Slots xs c ys) : c ≤ 2 := by
  cases h with
  | exact_ => decide
  | worker h => cases h <;> decide

theorem Slots.place {p : Permit} (h : Slots xs c ys) (ordinary : c ≤ p.slot) :
    ys[(physical c p).slot]? = xs[p.slot]? := by
  cases h with
  | exact_ => rfl
  | worker h =>
    have nz : c ≠ 0 := by cases h <;> decide
    rw [physical,if_neg nz]
    exact h.ordinal ordinary

structure Layout (source actuals : List String) (full : Bool) (ps qs : List Permit) where
  used : List String
  leading : used <+: source
  supplied : full → used = source
  count : Nat
  slots : Slots used count actuals
  limit : qs = permissions count ps

theorem Layout.selects (l : Layout source ys flag ps qs) (member : q ∈ qs) :
    ∃ p ∈ ps, l.count ≤ p.slot ∧ q = physical l.count p ∧ ys[q.slot]? = l.used[p.slot]? := by
  obtain ⟨p,here,ord,rfl⟩ := named (l.limit ▸ member)
  exact ⟨p,here,ord,rfl,l.slots.place ord⟩

theorem Layout.origin (l : Layout source ys flag ps qs) (member : q ∈ qs) (slot : ys[q.slot]? = some name) :
    ∃ p ∈ ps, l.count ≤ p.slot ∧ q = physical l.count p ∧ source[p.slot]? = some name := by
  obtain ⟨p,mem,ord,eq,src⟩ := l.selects member
  obtain ⟨rest,input⟩ := l.leading
  have at_ := src.symm.trans slot
  have isHere : (l.used ++ rest)[p.slot]? = l.used[p.slot]? := List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1
  rw [input] at isHere
  exact ⟨p,mem,ord,eq,isHere.trans at_⟩

private theorem select_prefix (v : Invocation) {d : Proc} (fits : Available names d) (n : Nat) :
    let xs := v.binding.operands.getD names
    let selected := select v (ValueInputs.bindings d) n
    selected <+: xs ∧ (v.binding.operands.isSome → selected = xs) := by
  unfold select
  cases v.binding.operands
  · rcases fits with h|h <;> simp [h,List.take_prefix]
  · simp

theorem Corresponds.layout (a : Available names caller) (b : Available names d) (rel : Corresponds caller v inv ps qs)
    (use : Transport.Choice p scope methods d src inv) :
    Nonempty (Layout (v.binding.operands.getD names) use.inputs v.binding.operands.isSome ps qs) := by
  have final := inputs_eq use.bound
  cases rel with
  | same binding =>
    have valid := select_prefix v b use.decl.args.length
    have entered : select v (ValueInputs.bindings d) use.decl.args.length = use.inputs := by
      simp only [select,binding] at *
      exact final
    rw [entered] at valid
    exact ⟨⟨use.inputs,valid.1,valid.2,0,.exact_,(permissions_self ps).symm⟩⟩
  | child n target _ root fetch xs ys entered out operands permitted =>
    have valid := select_prefix v a target.args.length
    rw [entered] at valid
    simp only [select,out,Option.getD_some] at final
    have nz : n ≠ 0 := by cases operands <;> decide
    exact ⟨⟨xs,valid.1,valid.2,n,.worker (final ▸ operands),(permissions_projected nz permitted).symm⟩⟩

theorem Receipt.layout {pub : Published program g d} (r : Receipt pub src ps) :
    Nonempty (Layout (r.request.binding.operands.getD (offered d)) r.result.route.choice.inputs
      r.request.binding.operands.isSome ps r.permits) :=
  r.projected.layout (offered_of pub.linked.initial) pub.defaults r.result.route.choice

end ViveProofs.CoreSyntax.Policy.Binding
