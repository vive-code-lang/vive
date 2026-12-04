-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import ViveProofs.Text.Prefix

/-! A call can omit its operands, pass an explicit empty list, or
    supply places in callee order. Grant tokens begin with an at-sign.
    Both groups retain their relative order in the input. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Source (Call)

def grant (w : String) := w.toList.head? == some '@'

def grants (words : List String) := words.filter grant

def places (words : List String) := words.filter (!grant ·)

private theorem grant_test (s : String) : s.startsWith "@" = grant s := by
  apply Bool.eq_iff_iff.mpr
  rw [Text.startsWith_iff]
  change (∃ rest, s.toList = '@' :: rest) ↔ (s.toList.head? == some '@')
  cases s.toList <;> simp

/-- Only an initial standalone with token introduces an explicit list. -/
inductive Introduction : List String → Bool → List String → Prop
  | explicit : Introduction ("with" :: ws) true ws
  | compact (ordinary : ws.head? ≠ some "with") : Introduction ws false ws

theorem Introduction.total (ws : List String) : ∃ mode args, Introduction ws mode args := by
  cases ws with
  | nil => exact ⟨_,_,.compact (by simp)⟩
  | cons head rest =>
    by_cases with_ : head = "with"
    · subst head; exact ⟨_,_,.explicit⟩
    · exact ⟨_,_,.compact (by simp [with_])⟩

inductive Operands : Bool → List String → Option (List String) → Prop
  | infer : Operands false [] none
  | empty : Operands true [] (some [])
  | dash : Operands mode ["-"] (some [])
  | listed (present : xs ≠ []) (ordinary : xs ≠ ["-"]) : Operands mode xs (some xs)

def Binding (words : List String) (call : Call) :=
  ∃ mode args, Introduction words mode args ∧ Operands mode (places args) call.operands ∧ call.grants = grants args

private def selected (mode : Bool) (xs : List String) :=
  if xs.isEmpty && !mode then none else some (if xs == ["-"] then [] else xs)

private theorem select_iff : selected mode args = out ↔ Operands mode args out := by
  constructor
  · rintro rfl
    by_cases empty : args = []
    · subst args
      cases mode
      · exact .infer
      · exact .empty
    · by_cases dash : args = ["-"]
      · subst args; simpa [selected] using Operands.dash (mode := mode)
      · simp [selected,empty,dash]
        exact .listed empty dash
  · intro h
    cases h with
    | infer | empty => rfl
    | dash => simp [selected]
    | listed ne no => simp [selected,ne,no]

private theorem read_intro (h : Introduction words mode args) :
    Call.parse words = ⟨selected mode (places args),grants args⟩ := by
  have key : (words.head? == some "with") = mode := by cases h <;> simp_all
  have strip : (if mode then words.drop 1 else words) = args := by cases h <;> rfl
  simp only [Call.parse,Call.select,key,strip,grant_test,List.partition_eq_filter_filter]
  rfl

theorem parse_iff : Call.parse words = call ↔ Binding words call := by
  constructor
  · rintro rfl
    obtain ⟨_,_,intro⟩ := Introduction.total words
    rw [read_intro intro]
    exact ⟨_,_,intro,select_iff.mp rfl,rfl⟩
  · rintro ⟨_,_,intro,sel,gs⟩
    rw [read_intro intro,select_iff.mpr sel,← gs]

/-- Syntactic invariants of a parsed call, before the operands are
    interpreted in a scope. -/
structure Printable (call : Call) : Prop where
  grants : ∀ g ∈ call.grants, grant g = true
  places : ∀ n ∈ call.operands.getD [], grant n = false
  explicit : call.operands ≠ some ["-"]

theorem Operands.subset (h : Operands mode xs out) : out.getD [] ⊆ xs := by
  cases h <;> simp

theorem Operands.noDash (h : Operands mode xs out) : out ≠ some ["-"] := by
  cases h <;> simp_all

theorem Binding.printable (h : Binding words c) : Printable c := by
  obtain ⟨_,_,_,sel,gs⟩ := h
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
    Vive.Source.Call.parse ("with" :: args) = ⟨some (explicitSlots args),grants args⟩ := by
  apply parse_iff.mpr
  refine ⟨true,args,.explicit,?_,rfl⟩
  unfold explicitSlots
  split
  · rename_i dash
    rw [dash]
    exact .dash
  · rename_i notDash
    cases e : places args with
    | nil => exact .empty
    | cons x xs => exact .listed (List.cons_ne_nil x xs) (e ▸ notDash)

end ViveProofs.CoreSyntax.Call
