-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Transfer
import ViveProofs.Arithmetic.Conversion.Permitted.Realize
import Vive.Core.Reference.Fuel
import ViveProofs.Arithmetic.Conversion.Permitted.Classification

/-!
# Permitted observations across numerical optimization

The staged public status and raw value are exactly the outcomes
of the numerical formula extracted from a selected procedure.
For a source and optimized tree with a common result policy,
their full sets of permitted results coincide, including every
arithmetic NaN payload. Their formulas can differ. The proof
uses the optimizer’s reference observation theorem to identify
the canonical value and the payload policy for its alternatives.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion (Verified inputs FloatTerm Tree Schema Program Classified)
open Arithmetic.Conversion.Permitted (Allows Outcome)
open Arithmetic.Floating (Calculates Root)
open Vive.Compiler.RenderedFloating.Export (Common)
open Arithmetic.Conversion (Publishes)
variable {c : Artifact source name product} {n : Nat} {schema : Schema n}

abbrev Expected (schema : Schema n) (xs : List Datum) (answer : Option Datum) :=
  Outcome Root.permitted (inputs (slots xs)) schema.tree (answer.map Datum.value)

theorem staged_iff (v : Option Datum) :
    Staged n out v.isSome v ↔ Publishes n (v.map Datum.value) v.isSome out := by
  cases v with
  | none => exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => .refusal⟩
  | some x =>
    constructor
    · intro h
      cases h with
      | value _ slot => exact ⟨rfl,fun _ => slot⟩
    · intro h
      exact .value x (h.2 rfl)

theorem staged_result {answer : Option Datum} :
    Permitted p q policy mem n xs answer ↔ Arithmetic.Conversion.Permitted.Returns p policy mem q (slots xs) n
      (answer.map Datum.value) := by
  simp only [Permitted, Arithmetic.Conversion.Permitted.Returns, Option.isSome_map, staged_iff]
  cases answer <;> rfl

theorem result_iff (form : Verified p q schema) (valid : FrameOccupancy.Composition.Inputs p.records q.decl (slots xs)) :
    Permitted p q policy mem n xs answer ↔ Expected schema xs answer :=
  staged_result.trans (Arithmetic.Conversion.Permitted.result_iff form.program valid)

theorem Finished.unique (a : Finished p q policy m index xs v) (b : Finished p q policy m index xs w) : v = w := by
  obtain ⟨_, left, first, h⟩ := a
  obtain ⟨_, right, second, t⟩ := b
  have eq := Machine.exec_unique first second
  have ret : v.isSome = w.isSome ∧ left = right := Machine.Stop.returned.inj (congrArg Prod.fst eq)
  rw [ret.1, ret.2] at h
  exact h.unique t

theorem finished_tree {val : Option Datum} (code : Program p q n tree)
    (valid : FrameOccupancy.Composition.Inputs p.records q.decl (slots xs))
    (result : tree.eval (inputs (slots xs)) = val.map Datum.value) : Finished p q policy m n xs val := by
  obtain ⟨ok, out, run, status, slot⟩ := Arithmetic.Conversion.program (policy := policy) (extra := 0) (m := m) code valid
  rw [result] at status slot
  cases val with
  | none =>
    cases status
    exact ⟨_, out, run, .refusal⟩
  | some x =>
    cases status
    exact ⟨_, out, run, .value x (slot rfl)⟩

theorem transport (tree : Tree) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) :
    ∃ v : Option Datum, tree.eval vars = v.map Datum.value := by
  induction tree with
  | reject => exact ⟨none,rfl⟩
  | accept expr =>
    cases expr with
    | fp p value => exact ⟨some (.fp p (value.eval vars p)),rfl⟩
    | encoded p value => exact ⟨some (.word (value.eval vars p).toNat.toUInt64),rfl⟩
    | word v => exact ⟨some (.word (v.eval vars)),rfl⟩
  | branch test _ _ yes no =>
    by_cases ok : test.holds vars <;> simp only [Tree.eval, ok, ↓reduceIte] <;> assumption

theorem classified_iff (form : Classified p q n kind)
    (valid : FrameOccupancy.Composition.Inputs p.records q.decl (slots xs)) :
    Permitted p q policy mem n xs answer ↔
      Arithmetic.Conversion.Permitted.Alternatives kind (form.tree.eval (inputs (slots xs))) (answer.map Datum.value) :=
  (staged_result.trans (Arithmetic.Conversion.Permitted.result_iff form.program valid)).trans
    (Arithmetic.Conversion.Permitted.outcome_iff form.tree form.valid)

theorem canonical_tree (form : Common c) (h : Legal c xs) :
    form.sourceForm.tree.eval (inputs (slots xs)) = form.targetForm.tree.eval (inputs (slots xs)) := by
  obtain ⟨a, src⟩ := transport form.sourceForm.tree (inputs (slots xs))
  obtain ⟨b, dst⟩ := transport form.targetForm.tree (inputs (slots xs))
  have original := finished_tree (policy := {}) (m := {}) form.sourceForm.program h.source src
  have target := finished_tree (policy := {}) (m := {}) form.targetForm.program (supplied c.call.signature h.target).toInputs dst
  have eq := ((finished_iff h).mp original).unique target
  rw [src,dst,eq]

theorem optimized_iff (form : Common c) (h : Legal c xs) :
    Permitted source c.original policy mem c.call.arity xs v ↔ Permitted c.target c.call.image.proc policy mem c.call.arity xs v := by
  rw [classified_iff form.sourceForm h.source, classified_iff form.targetForm (supplied c.call.signature h.target).toInputs, canonical_tree form h]

end ViveProofs.Exports.Floating
