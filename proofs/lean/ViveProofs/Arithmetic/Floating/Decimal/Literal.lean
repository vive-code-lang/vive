-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Decimal
import ViveProofs.Arithmetic.Floating.Decimal.Shortcuts
import ViveProofs.Arithmetic.Floating.Decimal.Parts
import ViveProofs.Text.Trim
import ViveProofs.Arithmetic.Floating.Signed
import ViveProofs.Arithmetic.Floating.Arithmetic

/-!
# VC-007 · Exact rounding of decimal floating-point literals

`ofDecimal_iff` characterizes the actual integer-only decoder
on the ratio given by the literal's original digits and signed
decimal scale. The rounding relation uses the format's binade
and its half-ULP cells, with ties to the even significand. Leading
zero removal and the two exponent shortcuts give that same result
for every integer exponent.

Negation after parsing gives the corresponding signed rounding
cell, covering negative zero, overflow and subnormal inputs. The
lexical result applies to every valid floating token in the grammar.
`single_rounding` exhibits a decimal for which rounding through
binary64 loses the final binary32 bit.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Vive.IEEE (Precision Raw zero infinity nearestEven pack ofDecimal)

variable {p : Precision} {n d : Nat}

private def finish (p : Precision) (digits : List Char) (e : Int) : Raw p :=
  let sig := (String.mk digits).dropWhile (· == '0')
  if sig.isEmpty then zero p false else fast p false sig.length sig.toNat! e

private theorem implementation (p : Precision) (s : String) :
    ofDecimal p s = finish p (collect s).1 (collect s).2 := by
  cases p <;> rfl

theorem ofDecimal_spec {text : String} (h : Literal text.toList n e) (p : Precision) : Result p false n e (ofDecimal p text) := by
  obtain ⟨ds, digits, rfl, parts⟩ := h.parts
  change collect text = _ at parts
  rw [implementation, parts]
  change Result _ _ _ _ (finish p ds e)
  unfold finish
  rw [Text.dropWhile]
  let sig := significant ds
  change Result p false (number ds) e
    (if (String.mk sig).isEmpty then zero p false else fast p false sig.length (String.mk sig).toNat! e)
  by_cases z : sig = []
  · have number_ : number ds = 0 := by
      rw [← number_significant ds]
      change number sig = 0
      rw [z]
      rfl
    rw [z, if_pos (by rfl)]
    apply zero_spec
    simp [numerator, number_]
  have more : (String.mk sig).isEmpty = false := (Text.filled _).mpr z
  have val : (String.mk sig).toNat! = number ds := (toNat digits.significant z).trans (number_significant ds)
  simp only [more, Bool.false_eq_true, ↓reduceIte, val]
  exact fast_spec (significant_span digits z)

theorem ofDecimal_iff {text : String} (h : Literal text.toList n e) : ofDecimal p text = raw ↔ Result p false n e raw :=
  ⟨fun eq => eq ▸ ofDecimal_spec h p, (ofDecimal_spec h p).unique⟩

def interpreted (p : Precision) (negative : Bool) (text : String) :=
  if negative then Vive.IEEE.negate p (ofDecimal p text) else ofDecimal p text

theorem signed_spec {text : String} (h : Literal text.toList n e) (p : Precision) (s : Bool) :
    Result p s n e (interpreted p s text) := by
  cases s with
  | false => exact ofDecimal_spec h p
  | true => exact Rounded.negated (ofDecimal_spec h p)

theorem signed_iff {text : String} (h : Literal text.toList n e) : interpreted p sign text = raw ↔ Result p sign n e raw :=
  ⟨fun eq => eq ▸ signed_spec h p sign, (signed_spec h p sign).unique⟩

theorem lexical_spec (h : Grammar.Lexical.Floating text) :
    ∃ n e, Literal text.toList n e ∧ ∀ p sign, Result p sign n e (interpreted p sign text) := by
  obtain ⟨n,e,form⟩ := lexical_read h
  exact ⟨n,e,form,signed_spec form⟩

open Vive.IEEE (ofDecimal convert)
open Grammar.Lexer (DigitTail Digit)

private theorem tail_plain (h : cs.all (fun c => decide (Digit false c))) : DigitTail false cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .digit h.1 (ih h.2)

private theorem plain (h : cs.all (fun c => decide (Digit false c))) (nz : cs ≠ []) : Run cs := by
  cases cs with
  | nil => contradiction
  | cons c cs =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, tail_plain h.2⟩

private theorem fraction {src : String} (f : List Char) (eq : src.toList = '1' :: '.' :: f)
    (digits : Run f) : Literal src.toList (number ('1' :: erase f)) (0 - (erase f).length) := by
  rw [eq]
  have form := Literal.point (ds := ['1']) (plain (by decide) (by decide)) digits .absent
  simpa [erase] using form

/-- The final decimal digit places x just above 1 + 2⁻²⁴. Rounding
    to binary64 first returns that midpoint, so its tie rounds down. -/
theorem single_rounding :
    let x := "1.0000000596046448"
    (ofDecimal .binary32 x).toNat = 0x3f800001 ∧
    (ofDecimal .binary64 x).toNat = 0x3ff0000010000000 ∧
    (convert .binary64 .binary32 (ofDecimal .binary64 x)).toNat = 0x3f800000 := by
  let x := "1.0000000596046448"
  let wide := BitVec.ofNat 64 0x3ff0000010000000
  have form : Literal x.toList 10000000596046448 (-16) := fraction "0000000596046448".toList rfl (plain (by decide) (by decide))
  have states : ofDecimal .binary32 x = BitVec.ofNat 32 0x3f800001 ∧
      ofDecimal .binary64 x = wide ∧ convert .binary64 .binary32 wide = BitVec.ofNat 32 0x3f800000 := by
    rw [ofDecimal_iff form, ofDecimal_iff form, convert_iff]
    refine ⟨?_,?_,?_⟩
    case' refine_1 => apply Rounding.positive (e := 0) (q := 0x800001)
    case' refine_2 => apply Rounding.positive (e := 0) (q := 0x10000010000000)
    case' refine_3 =>
      rw [show operand .binary64 wide = .rational false 0x10000010000000 1 (-52) by decide +kernel]
      apply Rounding.positive (e := 0) (q := 0x800000)
    case' refine_2.result => rw [show unpack .binary64 wide = ⟨false,1023,0x10000000⟩ by decide +kernel]
    all_goals first
      | decide +kernel
      | unfold Grid Below; decide +kernel
      | constructor <;> decide +kernel
      | apply GridResult.normal <;> decide +kernel
  change (ofDecimal .binary32 x).toNat = _ ∧ (ofDecimal .binary64 x).toNat = _ ∧ (convert .binary64 .binary32 (ofDecimal .binary64 x)).toNat = _
  rw [states.1, states.2.1, states.2.2]
  exact ⟨rfl,rfl,rfl⟩

end ViveProofs.Arithmetic.Floating.Decimal
