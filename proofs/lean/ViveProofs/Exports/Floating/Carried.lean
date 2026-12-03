-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Arithmetic
import ViveProofs.Arithmetic.Floating.Formula

/-!
# Word-carried floating expressions at the public C pointer

Each operand is checked against the declared binary width before
arithmetic. A word outside that range causes ordinary refusal
with its original caller store. With valid carriers, the typed
source and parsed public C entry return the exact mathematical
formula, rounding at each indicated operation. For the biquad
mix these sites are two products followed by an addition.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Conversion (Verified inputs FloatTerm Tree limits)
open Vive.Compiler.Correspondence.Conversion.Floating (checkedWidth)
open Arithmetic.Floating (Calculates Root)
open Renderer.Floating (canonical)

variable {c : Artifact source name product} {p : Precision} {n : Nat} {expr : FloatTerm}

def bitsWord {p : Precision} (bits : Raw p) := Datum.word bits.toNat.toUInt64

theorem limits_input (i : Nat) : limits .binary32 (.input i) = some (Lexical.Test.ofCmp .le (.input i) (.lit 0xffffffff)) :=
  rfl

abbrev carriedForm := Vive.Compiler.Correspondence.Conversion.Floating.carried

def words (ws : List UInt64) := ws.map Datum.word
def operands (ws : List UInt64) (i : Nat) := ws[i]?.getD 0

theorem inputs_words (ws : List UInt64) : inputs (slots (words ws)) = operands ws := by
  funext i
  simp only [inputs, slot_join, words, List.getElem?_map, operands]
  cases ws[i]? <;> rfl

theorem words_legal (form : Verified source c.original (carriedForm p n expr)) (ws : List UInt64) (size : ws.length = n) :
    Legal c (words ws) := by
  apply typed form
  change (words ws).map Datum.ty = List.replicate n .word
  rw [← size]
  simp [words, Datum.ty, List.map_map, Function.comp_def]
  exact List.map_const

abbrev Fits (p : Precision) (ws : List UInt64) := ∀ x ∈ ws, x.toNat < 2^p.width

abbrev Widths (p : Precision) (vars : Lexical.Inputs) (indices : List Nat) :=
  ∀ i ∈ indices, (vars i).toNat < 2^p.width

theorem fits_iff (ws : List UInt64) : Widths p (operands ws) (List.range ws.length) ↔ Fits p ws := by
  constructor
  · intro ok x mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have room := (List.getElem?_eq_some_iff.mp hit).1
    simpa [operands, hit] using ok _ (List.mem_range.mpr room)
  · intro ok i mem
    have room := List.mem_range.mp mem
    simp only [operands, getElem?_pos ws i room, Option.getD_some]
    exact ok _ (List.getElem_mem room)

theorem width32 (vars : Lexical.Inputs) (i : Nat) :
    (Lexical.Test.ofCmp .le (.input i) (.lit 0xffffffff)).holds vars ↔ (vars i).toNat < 2^Precision.binary32.width := by
  change (vars i).toNat ≤ 4294967295 ↔ (vars i).toNat < 4294967296
  omega

theorem checked_width (vars : Lexical.Inputs) (p : Precision) (i : Nat) (tree : Tree) :
    (checkedWidth p i tree).eval vars = if (vars i).toNat < 2^p.width then tree.eval vars else none := by
  cases p with
  | binary64 => rw [if_pos (show (vars i).toNat < 2^Precision.binary64.width from (vars i).toNat_lt)]; rfl
  | binary32 => simp only [checkedWidth, limits_input, Tree.eval, width32]

theorem checked_args (vars : Lexical.Inputs) (p : Precision) (indices : List Nat) (tree : Tree) :
    (indices.foldr (checkedWidth p) tree).eval vars = if Widths p vars indices then tree.eval vars else none := by
  induction indices with
  | nil => simp [Widths]
  | cons i tail ih =>
    rw [List.foldr_cons, checked_width, ih]
    simp only [Widths, List.forall_mem_cons]
    by_cases h : (vars i).toNat < 2^p.width <;> simp [h]

def carriedResult (p : Precision) (expr : FloatTerm) (ws : List UInt64) :=
  if Fits p ws then some (bitsWord (expr.eval (operands ws) p)) else none

theorem carried_value (form : Verified source c.original (carriedForm p n expr)) (ws : List UInt64) (size : ws.length = n) :
    Finished source c.original policy mem c.call.arity (words ws) (carriedResult p expr ws) := by
  apply formula form (words_legal form ws size)
  simp only [carriedForm, Vive.Compiler.Correspondence.Conversion.Floating.carried, inputs_words, checked_args, ← size, fits_iff, carriedResult]
  split <;> rfl

theorem carried_iff (form : Verified source c.original (carriedForm p n expr)) (ws : List UInt64) (size : ws.length = n)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl canonical (words ws) dst caller fuel = .returned status out) ↔
      if Fits p ws then status = true ∧ ∃ raw,
        Calculates Root.bits (operands ws) p expr raw ∧ out = publish caller dst (some (bitsWord raw))
      else status = false ∧ out = caller := by
  have h := reference_iff (policy := {}) (mem := {}) (words_legal form ws size) admit ready
  rw [known_iff h (carried_value form ws size), carriedResult]
  split
  · exact prescribed bitsWord (fun _ => Arithmetic.Floating.formula_iff)
  · rfl

end ViveProofs.Exports.Floating
