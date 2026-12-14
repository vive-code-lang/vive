-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import ViveProofs.Text.Prefix

/-! A call can omit its operands, pass an explicit empty list, or
    supply places in callee order. Grant tokens begin with an at-sign.
    Both groups retain their relative order in the input. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Source (Call hasMarker)

def grant (w : String) := w.toList.head? == some '@'

def grants (words : List String) := words.filter grant

def places (words : List String) := words.filter (!grant ·)

private theorem grant_test (s : String) : hasMarker s '@' = grant s := by
  rw [Bool.eq_iff_iff,hasMarker,Text.startsWith_iff,grant]
  cases s.toList <;> simp

inductive Operands : List String → Option (List String) → Prop
  | infer : Operands [] none
  | dash : Operands ["-"] (some [])
  | listed (present : xs ≠ []) (ordinary : xs ≠ ["-"]) : Operands xs (some xs)

def Binding (words : List String) (call : Call) :=
  Operands (places words) call.operands ∧ call.grants = grants words

private def selected (xs : List String) :=
  if xs.isEmpty then none else some (if xs == ["-"] then [] else xs)

private theorem select_iff : selected args = out ↔ Operands args out := by
  constructor
  · rintro rfl
    by_cases empty : args = []
    · subst args
      exact .infer
    · by_cases dash : args = ["-"]
      · subst args; simpa [selected] using Operands.dash
      · simp [selected,empty,dash]
        exact .listed empty dash
  · intro h
    cases h with
    | infer => rfl
    | dash => simp [selected]
    | listed ne no => simp [selected,ne,no]

theorem parse_iff : Call.parse words = call ↔ Binding words call := by
  obtain ⟨ops,gs⟩ := call
  simp only [Call.parse,Call.select,grant_test,List.partition_eq_filter_filter,Binding,←select_iff,
    Call.mk.injEq,grants,places,selected,Function.comp_def,eq_comm]

/-- Syntactic invariants of a parsed call, before the operands are
    interpreted in a scope. -/
structure Printable (call : Call) : Prop where
  grants : ∀ g ∈ call.grants, grant g = true
  places : ∀ n ∈ call.operands.getD [], grant n = false
  explicit : call.operands ≠ some ["-"]

theorem Operands.subset (h : Operands xs out) : out.getD [] ⊆ xs := by
  cases h <;> simp

theorem Operands.noDash (h : Operands xs out) : out ≠ some ["-"] := by
  cases h <;> simp_all

theorem Binding.printable (h : Binding words c) : Printable c := by
  obtain ⟨sel,gs⟩ := h
  refine ⟨?_,?_,sel.noDash⟩
  · intro x mem
    rw [gs] at mem
    exact (List.mem_filter.mp mem).2
  · intro x mem
    simpa using (List.mem_filter.mp (sel.subset mem)).2

/-- Operand binding uses the supplied places, or a prefix of caller
    formals if omitted. Either list must have exactly the callee arity. -/
theorem bind_iff : Call.bind c name locals arity = .ok actuals ↔
    actuals.length = arity ∧
    (c.operands = some actuals ∨ (c.operands = none ∧ actuals = locals.take arity)) := by
  have selection : c.operands.getD (locals.take arity) = actuals ↔
      c.operands = some actuals ∨ (c.operands = none ∧ actuals = locals.take arity) := by
    cases c.operands <;> simp [eq_comm]
  rw [← selection,Call.bind]
  generalize c.operands.getD (locals.take arity) = xs
  by_cases same : xs = actuals
  · subst xs
    by_cases enough : actuals.length = arity <;> simp [enough,pure,Except.pure,bind,Except.bind,throw]
  · by_cases enough : xs.length = arity <;> simp [same,enough,pure,Except.pure,bind,Except.bind,throw]

def explicitSlots (args : List String) := if places args = ["-"] then [] else places args

theorem explicit (args) :
    Call.parse (Call.given args) = ⟨some (explicitSlots args),grants args⟩ := by
  have all_ : args.all (hasMarker · '@') ↔ places args = [] := by
    simp [places,List.all_eq_true,List.filter_eq_nil_iff,grant_test]
  rw [parse_iff,Binding,←select_iff]
  unfold Call.given
  by_cases empty : places args = []
  · rw [if_pos (all_.mpr empty)]
    have dash : grant "-" = false := by decide
    simp [selected,explicitSlots,places,grants,dash,show args.filter _ = [] from empty]
  · rw [if_neg (mt all_.mp empty)]
    simp [selected,explicitSlots,empty]

end ViveProofs.CoreSyntax.Call
