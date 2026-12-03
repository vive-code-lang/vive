-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Unsigned
import ViveProofs.Renderer.Floating.Conversion.Native

/-!
# Compiling the binary64 ceiling and truncation workers

The file certificate contains the symbolic conversion tree, the
optimizer correspondence, and the parsed complete C definition.
The latter reads the argument as raw bits and performs integer
operations on them. Its result is independent of the floating
platform. `unsigned_iff` identifies every return or refusal in
both machines with the mathematical result on the decoded input.
-/

namespace ViveProofs.Renderer.Floating.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Raw)
open Arithmetic.Conversion (unsignedResult unsigned_expression unsigned_word argument supply)
open Arithmetic.Conversion.Scaling (packed)
open Flow.Optimized (Target)

structure Unsigned (files : Vive.Source.Files) (name : String) (up : Bool) extends Certificate files name (unsigned up) where
  raw : toCertificate.compiled.steps.image.primitives = []

abbrev Unsigned.compiled (cert : Unsigned files name up) := cert.toCertificate.compiled

def certifyUnsigned (files : Vive.Source.Files) (name : String) (up : Bool) : Result (Unsigned files name up) := do
  let worker ← certify files name (unsigned up)
  if h : worker.compiled.steps.image.primitives.isEmpty then return ⟨worker, by simpa using h⟩
  throw s!"'{name}' uses an arithmetic primitive in its emitted body"

theorem unsigned_compiled (cert : Unsigned files name up) (bits : Raw .binary64) :
    Correct cert.compiled policy m platform (argument bits) ((unsignedResult up bits).map packed) := by
  have model : Target cert.compiled platform := bits_require_nothing cert.raw platform
  have supplied := supply cert.computes.interface (rs := cert.worker.translation.selected.graph.records)
    (value := .fp .binary64 bits) rfl .fp
  simpa only [unsigned_expression] using correct cert.compiled cert.computes supplied model

/-- Both the original and emitted worker return exactly the specified
    value or refusal for every numerical platform in the C model. -/
theorem unsigned_iff (cert : Unsigned files name up) (bits : Raw .binary64) (result : Option UInt64) :
    Correct cert.compiled policy m platform (argument bits) (result.map Value.word) ↔
      unsignedResult up bits = result.map UInt64.toNat := by
  have actual := unsigned_compiled (policy := policy) (m := m) (platform := platform) cert bits
  constructor
  · intro hit
    exact (unsigned_word up bits result).mp (actual.unique hit)
  · intro resultEq
    rw [(unsigned_word up bits result).mpr resultEq] at actual
    exact actual

end ViveProofs.Renderer.Floating.Conversion
