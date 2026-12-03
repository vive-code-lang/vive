-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Arithmetic
import ViveProofs.Arithmetic.Floating.Pattern

/-!
# Numerical specification of the public word-carried square roots

The binary32 entry accepts exactly low-width input words. Every
64-bit carrier is valid for binary64. The square root is rounded
on its binary grid with midpoint comparisons on the squares.
The public reference result is its unique encoding, including
signed zero and canonical invalid results. An out-of-width input
refuses without publishing the private result.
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
open Vive.Compiler.Correspondence.Conversion (Tree Expression FloatTerm)
open Arithmetic.Floating (ResultBits Exact operand word_exact)
open Vive.IEEE (Binary)

variable {p : Precision}
open Vive.Compiler.Correspondence.Conversion (limits)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Arithmetic.Floating (root input)

abbrev sqrtForm := Vive.Compiler.Correspondence.Conversion.Floating.sqrt

def bitsWord {p : Precision} (bits : Raw p) := Datum.word bits.toNat.toUInt64

def rootResult (p : Precision) (x : UInt64) :=
  if x.toNat < 2^p.width then some (bitsWord (Vive.IEEE.sqrt p (input p x))) else none

theorem root_value (form : Verified source c.original (sqrtForm p)) (x : UInt64) :
    Finished source c.original policy mem c.call.arity [.word x] (rootResult p x) := by
  apply formula form (typed form rfl)
  cases p with
  | binary64 =>
    have within : x.toNat < 2^Precision.binary64.width := x.toNat_lt
    rw [rootResult, if_pos within]
    rfl
  | binary32 =>
    let env := inputs (slots [.word x])
    have check : (Test.ofCmp .le (.input 0) (.lit 0xffffffff)).holds env ↔ x.toNat < 2^Precision.binary32.width := by
      change x.toNat ≤ 4294967295 ↔ x.toNat < 4294967296
      omega
    change (sqrtForm .binary32).tree.eval env = _
    simp only [sqrtForm, Vive.Compiler.Correspondence.Conversion.Floating.sqrt, limits, Tree.eval, rootResult, check]
    split <;> rfl

theorem square_root_iff (form : Verified source c.original (sqrtForm p)) (x : UInt64)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl canonical [.word x] dst caller fuel = .returned status out) ↔
      if x.toNat < 2^p.width then
        status = true ∧ ∃ raw, (root p (input p x)).bits p raw ∧ out = publish caller dst (some (bitsWord raw))
      else status = false ∧ out = caller := by
  have h := reference_iff (policy := {}) (mem := {}) (typed (xs := [.word x]) form rfl) admit ready
  rw [known_iff h (root_value form x), rootResult]
  split
  · exact prescribed bitsWord (Arithmetic.Floating.sqrt_iff p (input p x))
  · rfl

end ViveProofs.Exports.Floating
