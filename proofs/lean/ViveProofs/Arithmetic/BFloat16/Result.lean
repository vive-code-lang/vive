-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.BFloat16.Formula
import ViveProofs.Arithmetic.Conversion.Library

/-!
# VC-001 · The public bfloat16 conversion workers

`widen_result` and `narrow_result` bind the bfloat16 field laws to
the selected procedures from captured source files. They apply to
the underlying single-word routines and the public module wrappers
that forward through imported workers. Each conversion succeeds on
every input word, uses only the indicated low bits, preserves the
caller memory and writes the exact encoding to its result slot.
-/

namespace ViveProofs.Arithmetic.BFloat16

open Vive.Core
open Conversion (WordLaw File Returned)
open Vive.Compiler.Correspondence.Conversion (Schema)

abbrev widening := Vive.Compiler.Correspondence.Conversion.BFloat16.widen
abbrev narrowing := Vive.Compiler.Correspondence.Conversion.BFloat16.narrow

def wideWord (canonical : Bool) (w : UInt64) := (wide canonical (low16 w)).toNat
def narrowWord (w : UInt64) := (narrow (low32 w)).toNat

theorem widen_law (mode : Bool) : WordLaw (widening mode) (wideWord mode) :=
  ⟨rfl, rfl, fun _ => ⟨_, rfl, widened_eval mode (.input 0)⟩⟩

theorem narrow_law : WordLaw narrowing narrowWord := ⟨rfl, rfl, fun _ => ⟨_, rfl, narrowed_eval (.input 0)⟩⟩

/-- Both widening functions succeed for every word. The result
    retains the low halfword as the high half of binary32, with
    either payload preservation or the specified canonical NaN. -/
theorem widen_result (cert : File files name (widening mode)) (w : UInt64) :
    Returned cert.translation.selected.graph cert.proc policy m (extra+cert.spec.program.fuel) w (wideWord mode w) :=
  cert.returns (widen_law mode) w

/-- The stored result is the unique nearest-even bfloat16 encoding,
    with canonical quiet NaN for any NaN input. -/
theorem narrow_result (cert : File files name narrowing) (w : UInt64) :
    ∃ bits, Narrows (source (low32 w)) (fields bits) ∧
      Returned cert.translation.selected.graph cert.proc policy m (extra+cert.spec.program.fuel) w bits.toNat :=
  ⟨narrow (low32 w), narrow_spec _, cert.returns narrow_law w⟩

end ViveProofs.Arithmetic.BFloat16
