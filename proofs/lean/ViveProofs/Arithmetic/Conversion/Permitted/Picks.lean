-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Permitted.Values
import ViveProofs.Arithmetic.Conversion.Effect

/-!
# Choices at a symbolic floating instruction

The symbolic reader recovers a typed numerical prediction from
the current operands. Every permitted result extends the formula
attached to the destination, including the chosen bits of an
arithmetic NaN. A word-to-pattern width test decides ordinary
refusal before any assignment. Copying transfers the actual
encoding that was already held in the source slot.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Floating (Calculates Root Prediction Completion RoundingRule Chooses Uniform)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {p : Precision} {i : Nat} {round : RoundingRule}

open Arithmetic.Floating (read_word_iff)
variable {d : Nat} {op : ScalarInstr} {a : Action}

def Produces (round : RoundingRule) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (d : Nat) (a : Action) (pred : Prediction) :=
  ∃ t, a.write = some (d,t) ∧ ∀ v, Chooses round pred v → if pass vars a then Allows round vars t v else v = none

theorem Produces.rounded {number : Root} (value : ∀ b, round p number b → Calculates round vars p t b) :
    Produces round vars d (assign d (.fp p t)) (.rounded p number) := by
  refine ⟨_,rfl,?_⟩
  rintro _ ⟨bits,rfl,choice⟩
  exact .fp (value bits choice)

theorem Produces.known (value : Allows round vars t v) : Produces round vars d (assign d t) (.fixed v) :=
  ⟨t, rfl, fun _ eq => eq.symm ▸ value⟩

theorem Produces.pattern (p : Precision) (x : Vive.Compiler.Correspondence.Lexical.Term) :
    Produces round vars d ⟨some (d,.fp p (.pattern x)), limits p x⟩ (.fixed (Floating.fromBits p (x.eval vars))) := by
  refine ⟨_,rfl,?_⟩
  rintro _ rfl
  simp only [limits_iff, Floating.fromBits]
  split
  · exact .fp .pattern
  · rfl

abbrev Copies (round : RoundingRule) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (slots : Slots) (d : Nat) (op : ScalarInstr) (a : Action) :=
  ∃ i t v, op = .copy i ∧ a = assign d t ∧ liveAt slots i = .ok v ∧ Allows round vars t (some v)

theorem picks (model : Holds round vars tbl slots) (calc_ : scalar? tbl d op = some a) :
    Copies round vars slots d op a ∨ ∃ pred, Arithmetic.Floating.Inputs slots op pred ∧ Produces round vars d a pred := by
  cases op <;> try contradiction
  all_goals simp [scalar?, bind, Option.bind_eq_some] at calc_
  case copy =>
    obtain ⟨_, read, rfl⟩ := calc_
    obtain ⟨v, h, value⟩ := model.read read
    exact .inl ⟨_,_,v,rfl,rfl,h,value⟩
  case fromBits =>
    obtain ⟨_, term, rfl⟩ := calc_
    exact .inr ⟨_, .fromBits ((read_word_iff ..).mp (model.word term)), .pattern ..⟩
  case ofInt =>
    obtain ⟨_, term, rfl⟩ := calc_
    exact .inr ⟨_, .ofInt (entered_integer model.word model.octets term), .rounded (fun _ h => .integer h)⟩
  case binary =>
    obtain ⟨_, x, _, y, rfl⟩ := calc_
    obtain ⟨_, hx, left⟩ := model.float x
    obtain ⟨_, hy, right⟩ := model.float y
    exact .inr ⟨_, .binary hx hy, .rounded (fun _ h => .binary left right h)⟩
  case fma =>
    obtain ⟨_, x, _, y, _, z, rfl⟩ := calc_
    obtain ⟨_, hx, left⟩ := model.float x
    obtain ⟨_, hy, right⟩ := model.float y
    obtain ⟨_, hz, third⟩ := model.float z
    exact .inr ⟨_, .fma hx hy hz, .rounded (fun _ h => .fma left right third h)⟩
  all_goals
    obtain ⟨_, term, rfl⟩ := calc_
    obtain ⟨_, held, val⟩ := model.float term
  case bits => exact .inr ⟨_, .bits held, .known (.project val)⟩
  case neg => exact .inr ⟨_, .neg held, .known (.fp (.neg val))⟩
  case sqrt => exact .inr ⟨_, .sqrt held, .rounded (fun _ h => .sqrt val h)⟩
  case convert => exact .inr ⟨_, .convert held, .rounded (fun _ h => .convert val h)⟩

theorem committed (model : Holds round vars tbl slots) (writes : IntegerWrite a) :
    Holds round vars (update tbl a) (commit vars slots a) := by
  unfold update commit
  cases h : a.write with
  | none => exact model
  | some pair =>
    obtain ⟨i,t⟩ := pair
    rw [IntegerWrite, h] at writes
    cases t <;> try contradiction
    · exact model.install _ .word
    · exact model.install _ .octet

theorem install (model : Holds round vars tbl slots) (prod : Produces round vars d a pred)
    (pick : Chooses round pred v) :
    if pass vars a then ∃ x, v = some x ∧ Holds round vars (update tbl a) (slots.set! d (some x))
    else v = none := by
  obtain ⟨expr, write, allowed⟩ := prod
  have value := allowed v pick
  split
  · rw [if_pos (by assumption)] at value
    obtain ⟨x,rfl⟩ := Option.isSome_iff_exists.mp value.present
    refine ⟨x, rfl, ?_⟩
    rw [update, write]
    exact model.install _ value
  · rw [if_neg (by assumption)] at value
    exact value

end ViveProofs.Arithmetic.Conversion.Permitted
