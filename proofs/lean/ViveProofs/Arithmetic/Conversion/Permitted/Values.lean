-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Frames
import ViveProofs.Arithmetic.Floating.Completion
import ViveProofs.Arithmetic.Floating.Selection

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
open Arithmetic.Floating (Calculates Root Prediction Completion RoundingRule Chooses Uniform)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {p : Precision} {i : Nat} {round : RoundingRule}

inductive Allows (round : RoundingRule) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) : Expression → Option Value → Prop where
  | word : Allows round vars (.word t) (some (.word (t.eval vars)))
  | octet : Allows round vars (.octet t) (some (.octet (t.eval vars).toUInt8))
  | fp {p : Precision} {bits : Raw p} (value : Calculates round vars p t bits) :
      Allows round vars (.fp p t) (some (.fp p bits))
  | encoded {p : Precision} {bits : Raw p} (value : Calculates round vars p t bits) :
      Allows round vars (.encoded p t) (some (.word bits.toNat.toUInt64))

def Outcome (round : RoundingRule) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) : Tree → Option Value → Prop
  | .reject, v => v = none
  | .accept x, v => Allows round vars x v
  | .branch test yes no, v => if test.holds vars then Outcome round vars yes v else Outcome round vars no v

theorem Allows.present (h : Allows round vars x v) : v.isSome := by cases h <;> rfl

theorem Allows.reference (x : Expression) : Allows Root.permitted vars x (some (x.eval vars)) := by
  cases x with
  | word => exact .word
  | octet => exact .octet
  | fp | encoded => constructor; exact (Arithmetic.Floating.calculates ..).allowed

theorem Allows.project (h : Calculates round vars p t bits) :
    Allows round vars (Expression.bits p t) (some (.word bits.toNat.toUInt64)) := by
  cases t <;> try exact .encoded h
  case pattern term =>
    cases h
    change Allows round vars _ (some (.word ((FloatTerm.pattern term).eval vars p).toNat.toUInt64))
    rw [← bits_value]
    cases p <;> exact .word

abbrev Holds (round : RoundingRule) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots) := Model vars tbl slots (Allows round vars)

theorem of_model (model : Model vars tbl slots) : Holds Root.permitted vars tbl slots :=
  ⟨model.size, fun i t hit => by rw [model.value i t hit]; exact .reference _⟩

theorem Holds.read (model : Holds round vars tbl slots) (hit : tbl.get i = some x) :
    ∃ v, liveAt slots i = .ok v ∧ Allows round vars x (some v) := by
  have ok := model.value i x hit
  obtain ⟨v, val⟩ := Option.isSome_iff_exists.mp ok.present
  exact ⟨v, by simp only [liveAt, val, pure, Except.pure], val ▸ ok⟩

theorem Holds.octets (model : Holds round vars tbl slots) : OctetReads vars tbl slots := by
  intro i t h
  have val := model.value _ _ h
  generalize slots[i]?.join = v at val ⊢
  cases val; rfl

theorem Holds.word (model : Holds round vars tbl slots) : WordReads vars tbl slots :=
  fun term => model.word_of (fun _ _ h => by cases h; rfl) term

theorem Allows.float (h : Allows round vars (.fp p x) v) :
    ∃ bits, v = some (.fp p bits) ∧ Calculates round vars p x bits := by
  cases h
  exact ⟨_,rfl,by assumption⟩

theorem Allows.pattern (h : Allows round vars (.encoded p x) v) :
    ∃ bits, v = some (.word bits.toNat.toUInt64) ∧ Calculates round vars p x bits := by
  cases h
  exact ⟨_,rfl,by assumption⟩

theorem Holds.float (model : Holds round vars tbl slots) (term : tbl.float? p i = some t) :
    ∃ bits, Arithmetic.Floating.FloatAt slots p i bits ∧ Calculates round vars p t bits := by
  unfold Table.float? at term
  split at term <;> try contradiction
  rename_i q x hit
  split at term <;> try contradiction
  subst q
  cases term
  obtain ⟨bits, slot, val⟩ := (model.value i _ hit).float
  exact ⟨bits, Option.join_eq_some.mp slot, val⟩

theorem Holds.patterns (model : Holds round vars tbl slots) : PatternReads vars tbl slots := by
  intro p i t bits got source
  obtain ⟨raw,read,calc_⟩ := model.float got
  have known := Allows.project calc_
  rw [source] at known
  refine ⟨raw,(Arithmetic.Floating.read_float_iff ..).mpr read,?_⟩
  generalize raw.toNat.toUInt64 = n at known ⊢
  cases known
  rfl

theorem initial_Holds {q : CheckedProc} (args : FrameOccupancy.Composition.Inputs rs q.decl input) :
    Holds round (inputs input) (initial q) (entrySlots q input) := by
  have model := enter args
  refine ⟨model.size, fun i t found => ?_⟩
  rw [model.value _ _ found]
  obtain ⟨slot, _, _, expr⟩ := input_expr found
  cases ty : slot.ty <;> rw [ty] at expr <;> try contradiction
  case word => cases expr; exact .word
  case octet => cases expr; exact .octet
  case integer d =>
    by_cases oct : d.storage == .octet <;> simp [Expression.input,oct] at expr
    · cases expr; exact .octet
    · cases expr; exact .word
  case fp => cases expr; exact .fp .pattern

theorem Allows.enforce (h : Allows Root.permitted vars t v) :
    ∃ k, ∀ w, Allows (Uniform k) vars t w → w = v := by
  cases h with
  | word | octet =>
    refine ⟨0, fun _ other => ?_⟩
    cases other
    rfl
  | fp value | encoded value =>
    obtain ⟨k, force⟩ := value.enforce
    refine ⟨k, fun _ other => ?_⟩
    cases other
    rename_i pick
    rw [force _ pick]

theorem Outcome.enforce {tree : Tree} (h : Outcome Root.permitted vars tree v) :
    ∃ k, ∀ w, Outcome (Uniform k) vars tree w → w = v := by
  induction tree with
  | reject => exact ⟨0, fun _ same => same.trans h.symm⟩
  | accept => exact Allows.enforce h
  | branch test _ _ yes no =>
    by_cases t : test.holds vars <;> simp only [Outcome, t, ↓reduceIte] at h ⊢
    · exact yes h
    · exact no h

end ViveProofs.Arithmetic.Conversion.Permitted
