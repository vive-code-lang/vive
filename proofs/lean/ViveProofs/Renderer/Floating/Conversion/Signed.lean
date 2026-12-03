-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Signed
import ViveProofs.Renderer.Floating.Conversion.Native

/-!
# VC-007 · Compiling the standard signed integer conversion

`signed_iff` identifies the unique result of the original source
and the rendered C definition, for every two's-complement input
word. The native premise concerns rounding an unsigned magnitude.
`Correct.bits` retrieves the representation in the output object.
-/

namespace ViveProofs.Renderer.Floating.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Conversion
open Arithmetic.Floating (IntegerBits signedConvert signedConvert_spec signedConvert_iff)
open Vive.Compiler.Correspondence.SignedWord (integer)
open Flow.Optimized (Target)

theorem signed_compiled (cert : Certificate files name (signed p)) (x : UInt64) (host : Target cert.compiled platform) :
    Correct cert.compiled policy m platform (unary (.word x)) (some (.fp p (signedConvert p x))) := by
  have supplied := supply cert.computes.interface (rs := cert.worker.translation.selected.graph.records) (value := .word x) rfl .word
  simpa only [signed_expression, unary_word] using correct cert.compiled cert.computes supplied host

/-- The complete operation in the original source and the rendered
    C worker produces exactly the nearest-even encoding of the
    signed 64-bit integer for every input pattern. -/
theorem signed_iff (cert : Certificate files name (signed p)) (x : UInt64) (host : Target cert.compiled platform) :
    Correct cert.compiled policy m platform (unary (.word x)) (some (.fp p bits)) ↔ IntegerBits p (integer x) bits := by
  have actual := signed_compiled (policy := policy) (m := m) cert x host
  constructor
  · intro hit
    have eq := Option.some.inj (actual.unique hit)
    cases eq
    exact signedConvert_spec p x
  · intro rounded
    rw [(signedConvert_iff p x).mpr rounded] at actual
    exact actual

end ViveProofs.Renderer.Floating.Conversion
