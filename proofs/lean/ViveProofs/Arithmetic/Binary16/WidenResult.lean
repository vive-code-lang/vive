-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.WidenFormula
import ViveProofs.Arithmetic.Conversion.Library

/-!
# VC-001 · Widening through the selected binary16 library workers

The source reader follows the quiet and canonical wrappers into
the shared widening worker and restores its result to the caller.
The comparison tree gives the exact output for every 64-bit input,
using the low sixteen bits as a binary16 encoding. Decoding the
stored bits yields the specified numerical value and NaN policy.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16 (align tiny special normal sign magnitude adjust widths)
open Conversion.Scaling (natural minus plus times mask join bit setBit)
open Floating (Fields)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term} {v : Fields}
open Vive.Core Reference
open Conversion (WordLaw File Returned)
open Vive.Compiler.Correspondence.Conversion (Tree Expression)

abbrev widening := Vive.Compiler.Correspondence.Conversion.Binary16.widen

def wideWord (mode : Policy) (w : UInt64) := (wide mode (low16 w)).toNat

private theorem leaf (mode : Policy) (valid : valid v) (hm : natural env m = mag16 v)
    (h : natural env y = pattern .raw v) :
    ∃ w, (Tree.accept (.word (adjust mode m y))).eval env = some (.word w) ∧ w.toNat = pattern mode v :=
  ⟨_, rfl, adjust_eval mode valid hm h⟩

theorem widths_eval (mode : Policy) (valid : valid v) (hs : natural env s = sign32 v) (hm : natural env m = mag16 v) :
    ∃ w, (widths mode s m).eval env = some (.word w) ∧ w.toNat = pattern mode v := by
  have ok := valid
  change v.exponent ≤ 31 ∧ v.fraction < 1024 at ok
  have zero : (Test.ofCmp .eq m (.lit 0)).holds env ↔ v.exponent = 0 ∧ v.fraction = 0 := by
    change natural env m = 0 ↔ _
    rw [hm]
    unfold mag16
    omega
  have large : (Test.ofCmp .le (.lit 1024) m).holds env ↔ v.exponent ≠ 0 := by
    change 1024 ≤ natural env m ↔ _
    rw [hm]
    unfold mag16
    omega
  have spec : (Test.ofCmp .le (.lit 31744) m).holds env ↔ v.exponent = 31 := by
    change 31744 ≤ natural env m ↔ _
    rw [hm]
    unfold mag16
    omega
  simp only [widths, Tree.eval, zero, large, spec]
  split
  · split
    · exact leaf mode valid hm (special_eval hs hm (by assumption) ok.2)
    · exact leaf mode valid hm (normal_eval hs hm (by assumption) (by omega) ok.2)
  split
  · rename_i h
    apply leaf mode valid hm
    rw [hs]
    simp only [pattern, extend, h.1, h.2, ↓reduceIte, Floating.encoding, Nat.zero_mul, Nat.add_zero]
    rfl
  · have low : v.exponent = 0 := by omega
    have frac : natural env m = v.fraction := by simpa [mag16, low] using hm
    exact leaf mode valid hm (tiny_eval hs frac low (by omega) ok.2)

theorem widen_law (mode : Policy) : WordLaw (widening mode) (wideWord mode) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  rw [wideWord, wide_bits]
  apply widths_eval mode (Half.unpack_valid ..) (sign_eval (.input 0)) (magnitude_eval (.input 0))

theorem widen_result (cert : File files name (widening mode)) (w : UInt64) :
    ∃ bits, Vive.IEEE.decode .binary32 bits = expanded mode (decoded (low16 w)) ∧
      Returned cert.translation.selected.graph cert.proc policy mem (extra+cert.spec.program.fuel) w bits.toNat :=
  ⟨wide mode (low16 w), wide_exact .., cert.returns (widen_law mode) w⟩

end ViveProofs.Arithmetic.Binary16
