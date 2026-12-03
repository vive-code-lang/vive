-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Formula
import ViveProofs.Arithmetic.Conversion.Signed
import ViveProofs.Arithmetic.Conversion.Unsigned

/-!
# Exact numerical results at the public integer/float boundary

The signed integer helper publishes the nearest-even result of
the signed 64-bit input after the thread-control admission. Its
worker uses only the uniquely determined integer cast. The
unsigned helpers use bit operations on the input binary64
encoding. Their specified ceiling or truncation either fits
the destination or causes a refusal preserving the caller
store. The selected formula and public image are checked
against the same original procedure.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Export (Public Signature parameters)
open Native.FloatingC.Workers (storage)
open Vive.C.Scalar (CType Store Status put)
open Vive.C.Floating (Worker Platform carrier)
open FrameOccupancy.Composition (Shaped layout Inputs)
open Renderer.Floating (representation initial fits_carrier)
open Vive.Compiler.RenderedFloating (SameParameters key)
open Vive.Compiler.Rendered (Path)
open Renderer.Optimization (Observation Completed)
open Vive.Compiler.Optimization (observed)
open Renderer.Floating (Requires canonical)

variable {c : Artifact source name product} {xs : List Datum}
open Renderer.Floating.Group (Paired issued_reference issued_unique)
open Arithmetic.Floating (Prediction Completion)

variable {dst : Nat} {caller : Store}
open Vive.Compiler.Correspondence.Conversion (Verified inputs)
open Vive.Compiler.Correspondence.Conversion (signed unsigned)
open Arithmetic.Conversion (signed_expression unsigned_expression unsignedResult)
open Arithmetic.Floating (signedConvert IntegerBits signedConvert_iff)
open Vive.Compiler.Correspondence.SignedWord (integer)

variable {p : Precision}

theorem signed_value (form : Verified source c.original (signed p)) (x : UInt64) :
    Finished source c.original policy m c.call.arity [.word x] (some (.fp p (signedConvert p x))) := by
  apply formula form (typed form rfl)
  rw [signed_expression]
  rfl

theorem signed_iff (form : Verified source c.original (signed p)) (x : UInt64)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller)
    (one : c.call.image.singleResult) (target : Renderer.Floating.Group.Requires c.call.image platform) :
    (∃ fuel, run c.call ctrl platform [.word x] dst caller fuel = .returned status out) ↔
      status = true ∧ ∃ bits, IntegerBits p (integer x) bits ∧ out = publish caller dst (some (.fp p bits)) := by
  have legal := typed (xs := [.word x]) form rfl
  have both := unique_iff (policy := {}) (mem := {}) legal admit ready one target
  rw [known_iff both (signed_value form x)]
  constructor
  · rintro ⟨ok, stored⟩
    exact ⟨ok, _, (signedConvert_iff p x).mp rfl, stored⟩
  · rintro ⟨ok, bits, exact, stored⟩
    rw [← (signedConvert_iff p x).mpr exact] at stored
    exact ⟨ok, stored⟩

def integerResult (up : Bool) (x : Raw .binary64) :=
  (unsignedResult up x).map (fun n => Datum.word n.toUInt64)

theorem unsigned_value (form : Verified source c.original (unsigned up)) (x : Raw .binary64) :
    Finished source c.original policy m c.call.arity [.fp .binary64 x] (integerResult up x) := by
  apply formula form (typed form rfl)
  change (unsigned up).tree.eval (inputs (Arithmetic.Conversion.argument x)) = _
  rw [unsigned_expression, integerResult]
  cases unsignedResult up x <;> rfl

theorem unsigned_iff (form : Verified source c.original (unsigned up)) (x : Raw .binary64)
    (raw : c.call.adapter.strict = false) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl platform [.fp .binary64 x] dst caller fuel = .returned status out) ↔
      Published caller dst (integerResult up x) status out := by
  have legal := typed (xs := [.fp .binary64 x]) form rfl
  exact known_iff (unguarded_iff (policy := {}) (mem := {}) legal raw ready) (unsigned_value form x)

end ViveProofs.Exports.Floating
