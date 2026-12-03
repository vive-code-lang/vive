-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Frames
import ViveProofs.Arithmetic.Floating.Formula

/-!
# Realizing symbolic formulas with permitted IEEE choices

A symbolic word term denotes its exact integer value. Each
floating expression or exposed pattern denotes the result of
its nested arithmetic under the permitted rounding relation.
An occupied slot carries that value from its producing operation.
The same frame relation survives gathering, moves, copies and
positional restoration at ordinary calls.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Floating (Calculates Root Prediction Completion)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {p : Precision} {i : Nat}

inductive Allows (vars : Vive.Compiler.Correspondence.Lexical.Inputs) : Expression → Option Value → Prop where
  | word : Allows vars (.word t) (some (.word (t.eval vars)))
  | fp {p : Precision} {bits : Raw p} (value : Calculates Root.permitted vars p t bits) :
      Allows vars (.fp p t) (some (.fp p bits))
  | encoded {p : Precision} {bits : Raw p} (value : Calculates Root.permitted vars p t bits) :
      Allows vars (.encoded p t) (some (.word bits.toNat.toUInt64))

def Outcome (vars : Vive.Compiler.Correspondence.Lexical.Inputs) : Tree → Option Value → Prop
  | .reject, v => v = none
  | .accept x, v => Allows vars x v
  | .branch test yes no, v => if test.holds vars then Outcome vars yes v else Outcome vars no v

theorem Allows.present (h : Allows vars x v) : v.isSome := by cases h <;> rfl

theorem Allows.reference (x : Expression) : Allows vars x (some (x.eval vars)) := by
  cases x with
  | word => exact .word
  | fp | encoded => constructor; exact (Arithmetic.Floating.calculates ..).allowed

theorem Allows.project (h : Calculates Root.permitted vars p t bits) :
    Allows vars (Expression.bits p t) (some (.word bits.toNat.toUInt64)) := by
  cases t <;> try exact .encoded h
  case pattern term =>
    cases h
    change Allows vars _ (some (.word ((FloatTerm.pattern term).eval vars p).toNat.toUInt64))
    rw [← bits_value]
    exact .reference _

abbrev Holds (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots) := Model vars tbl slots (Allows vars)

theorem of_model (model : Model vars tbl slots) : Holds vars tbl slots :=
  ⟨model.size, fun i t hit => by rw [model.value i t hit]; exact .reference _⟩

theorem Holds.read (model : Holds vars tbl slots) (hit : tbl.get i = some x) :
    ∃ v, liveAt slots i = .ok v ∧ Allows vars x (some v) := by
  have ok := model.value i x hit
  obtain ⟨v, val⟩ := Option.isSome_iff_exists.mp ok.present
  exact ⟨v, by simp only [liveAt, val, pure, Except.pure], val ▸ ok⟩

theorem Holds.word (model : Holds vars tbl slots) : WordReads vars tbl slots :=
  fun term => model.word_of (fun _ _ h => by cases h; rfl) term

theorem Allows.float (h : Allows vars (.fp p x) v) :
    ∃ bits, v = some (.fp p bits) ∧ Calculates Root.permitted vars p x bits := by
  cases h
  exact ⟨_,rfl,by assumption⟩

theorem Allows.pattern (h : Allows vars (.encoded p x) v) :
    ∃ bits, v = some (.word bits.toNat.toUInt64) ∧ Calculates Root.permitted vars p x bits := by
  cases h
  exact ⟨_,rfl,by assumption⟩

theorem Holds.float (model : Holds vars tbl slots) (term : tbl.float? p i = some t) :
    ∃ bits, Arithmetic.Floating.FloatAt slots p i bits ∧ Calculates Root.permitted vars p t bits := by
  unfold Table.float? at term
  split at term <;> try contradiction
  rename_i q x hit
  split at term <;> try contradiction
  subst q
  cases term
  obtain ⟨bits, slot, val⟩ := (model.value i _ hit).float
  exact ⟨bits, Option.join_eq_some.mp slot, val⟩

end ViveProofs.Arithmetic.Conversion.Permitted
