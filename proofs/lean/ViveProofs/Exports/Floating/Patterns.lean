-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Permitted

/-!
# Public word carriers under the runtime IEEE profile

After successful thread admission, exactly the argument tuples
within the declared precision succeed. Each such invocation
publishes the encoding of the nested expression, with a valid
choice at every producing operation. Its binary32 representation
is zero-extended into the public word. The refusal paths identify
the entire original caller store.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion (Verified inputs FloatTerm Tree Schema)
open Arithmetic.Conversion.Permitted (Allows Outcome)
open Arithmetic.Floating (Calculates Root)
open Native.FloatingC.Export (Runtime)
open Renderer.Floating.Group (Required)
variable {c : Artifact source name product} {n : Nat} {schema : Schema n}

open Vive.Compiler.Correspondence.Conversion (limits)
open Vive.Compiler.Correspondence.Conversion.Floating (checkedWidth)
variable {p : Precision} {expr : FloatTerm}

theorem width_outcome (p : Precision) (i : Nat) (body : Tree) :
    Outcome Root.permitted vars (checkedWidth p i body) val ↔
      if (vars i).toNat < 2^p.width then Outcome Root.permitted vars body val else val = none := by
  cases p with
  | binary64 => rw [if_pos (show (vars i).toNat < 2^Precision.binary64.width from (vars i).toNat_lt)]; rfl
  | binary32 => simp only [checkedWidth, limits_input, Outcome, width32]

theorem widths_outcome (p : Precision) (indices : List Nat) (body : Tree) :
    Outcome Root.permitted vars (indices.foldr (checkedWidth p) body) val ↔
      if Widths p vars indices then Outcome Root.permitted vars body val else val = none := by
  induction indices with
  | nil => simp [Widths]
  | cons i tail ih =>
    rw [List.foldr_cons, width_outcome, ih]
    simp only [Widths, List.forall_mem_cons]
    by_cases h : (vars i).toNat < 2^p.width <;> simp [h]

theorem expects_bits {ws : List UInt64} (size : ws.length = n) :
    Expected (carriedForm p n expr) (words ws) v ↔
      if Fits p ws then ∃ raw, Calculates Root.permitted (operands ws) p expr raw ∧ v = some (bitsWord raw)
      else v = none := by
  simp only [Expected, inputs_words, carriedForm, Vive.Compiler.Correspondence.Conversion.Floating.carried,
    widths_outcome, ← size, fits_iff]
  split
  · constructor
    · intro h
      obtain ⟨_, eq, ok⟩ := Allows.pattern h
      exact ⟨_,ok,payload eq⟩
    · rintro ⟨_, value, rfl⟩
      exact .encoded value
  · simp

theorem runtime_carried (form : Verified source c.original (carriedForm p n expr)) (rt : Runtime c.call profile ieee envText)
    (words_ : List UInt64) (size : words_.length = n) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Required rt.arithmetic.worker.header.library c.call.image platform)
    (forward : c.call.image.Forward) (enough : c.call.image.budget ≤ fuel) :
    if Enabled c profile regs ∧ Fits p words_ then
      ∃ raw, Calculates Root.permitted (operands words_) p expr raw ∧
        invoke c rt regs order platform (words words_) dst caller fuel = reports caller dst (some (bitsWord raw))
    else invoke c rt regs order platform (words words_) dst caller fuel = .returned false caller := by
  have run := runtime_formula (regs := regs) (order := order) form rt (words_legal form words_ size) ready stable target forward enough
  by_cases enabled : Enabled c profile regs
  · simp only [enabled, true_and, ↓reduceIte] at run ⊢
    obtain ⟨v, result, done⟩ := run
    rw [expects_bits size] at result
    split
    · rw [if_pos (by assumption)] at result
      obtain ⟨raw, val, rfl⟩ := result
      exact ⟨raw,val,done⟩
    · rw [if_neg (by assumption)] at result
      subst v
      exact done
  · simpa only [enabled,false_and,↓reduceIte] using run

theorem public_carried (form : Verified source c.original (carriedForm p n expr)) (ws : List UInt64) (size : ws.length = n)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Renderer.Floating.Group.Requires c.call.image platform)
    (done : run c.call ctrl platform (words ws) dst caller fuel = .returned status out) :
    if Fits p ws then status = true ∧ ∃ raw, Calculates Root.permitted (operands ws) p expr raw ∧
      out = publish caller dst (some (bitsWord raw))
    else status = false ∧ out = caller := by
  obtain ⟨v,⟨ok, pub⟩, result⟩ := public_formula form (words_legal form ws size) admit ready stable target done
  rw [expects_bits size] at result
  split
  · rw [if_pos (by assumption)] at result
    obtain ⟨raw, value, rfl⟩ := result
    exact ⟨ok,raw,value,pub⟩
  · rw [if_neg (by assumption)] at result
    subst v
    exact ⟨ok,pub⟩

theorem source_carried (form : Verified source c.original (carriedForm p n expr)) (ws : List UInt64) (size : ws.length = n) :
    Permitted source c.original policy mem c.call.arity (words ws) answer ↔
      if Fits p ws then ∃ raw, Arithmetic.Floating.Options expr.variableNaN p (expr.eval (operands ws) p) raw ∧
        answer = some (bitsWord raw)
      else answer = none := by
  rw [permitted_formula_iff form (words_legal form ws size), expects_bits size]
  simp only [Calculates.options]

end ViveProofs.Exports.Floating
