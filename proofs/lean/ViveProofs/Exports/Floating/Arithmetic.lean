-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Formula
import Vive.Compiler.Correspondence.Conversion.Floating

/-!
# Exact public postconditions for typed IEEE operations

The supplied operands retain every raw bit through the public
wrapper. When the selected schema is a typed binary operation
or fused multiply-add, the mathematical result characterizes
the final pointer contents. The fused result rounds the exact
product plus the addend once. The reference platform implements
these postconditions for every pattern, including the canonical
quiet result for an invalid operation.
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

abbrev binaryForm := Vive.Compiler.Correspondence.Conversion.Floating.binary
abbrev fusedForm := Vive.Compiler.Correspondence.Conversion.Floating.fma
abbrev term := Vive.Compiler.Correspondence.Conversion.Floating.operand

def pair {p : Precision} (x y : Raw p) := [Datum.fp p x, Datum.fp p y]
def triple {p : Precision} (x y z : Raw p) := [Datum.fp p x, Datum.fp p y, Datum.fp p z]

theorem operand_eval {raw : Raw p} {i : Nat} (arg : xs[i]? = some (.fp p raw)) : (term i).eval (inputs (slots xs)) p = raw := by
  have bits : inputs (slots xs) i = raw.toNat.toUInt64 := by
    rw [inputs, slot_join, arg]
    rfl
  change BitVec.ofNat p.width (inputs (slots xs) i).toNat = _
  rw [bits, word_exact]
  simp

theorem binary_value (form : Verified source c.original (binaryForm p op)) (x y : Raw p) :
    Finished source c.original policy mem c.call.arity (pair x y) (some (.fp p (op.apply p x y))) := by
  apply formula form (typed form rfl)
  have left := operand_eval (xs := pair x y) (i := 0) (raw := x) rfl
  have right := operand_eval (xs := pair x y) (i := 1) (raw := y) rfl
  let env := inputs (slots (pair x y))
  change some (Value.fp p (op.apply p ((term 0).eval env p) ((term 1).eval env p))) = _
  unfold env
  rw [left, right]
  rfl

theorem fused_value (form : Verified source c.original (fusedForm p)) (x y z : Raw p) :
    Finished source c.original policy mem c.call.arity (triple x y z) (some (.fp p (Vive.IEEE.fma p x y z))) := by
  apply formula form (typed form rfl)
  have a := operand_eval (xs := triple x y z) (i := 0) (raw := x) rfl
  have b := operand_eval (xs := triple x y z) (i := 1) (raw := y) rfl
  have d := operand_eval (xs := triple x y z) (i := 2) (raw := z) rfl
  let env := inputs (slots (triple x y z))
  change some (Value.fp p (Vive.IEEE.fma p ((term 0).eval env p) ((term 1).eval env p) ((term 2).eval env p))) = _
  unfold env
  rw [a, b, d]
  rfl

theorem prescribed {spec : Raw p → Prop} {bits : Raw p} (publishAs : Raw p → Datum) (declared : ∀ b, bits = b ↔ spec b) :
    Published caller dst (some (publishAs bits)) status out ↔
      status = true ∧ ∃ b, spec b ∧ out = publish caller dst (some (publishAs b)) := by
  constructor
  · rintro ⟨ok, written⟩
    exact ⟨ok, bits, (declared bits).mp rfl, written⟩
  · rintro ⟨ok, b, value, written⟩
    rw [← (declared b).mpr value] at written
    exact ⟨ok, written⟩

theorem binary_iff (form : Verified source c.original (binaryForm p op)) (x y : Raw p)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl canonical (pair x y) dst caller fuel = .returned status out) ↔
      status = true ∧ ∃ raw, ResultBits p (Exact.binary op (operand p x) (operand p y)) raw ∧
        out = publish caller dst (some (.fp p raw)) := by
  have h := reference_iff (policy := {}) (mem := {}) (typed (xs := pair x y) form rfl) admit ready
  exact (known_iff h (binary_value form x y)).trans (prescribed (.fp p) (Arithmetic.Floating.binary_iff op p x y))

theorem fused_iff (form : Verified source c.original (fusedForm p)) (x y z : Raw p)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl canonical (triple x y z) dst caller fuel = .returned status out) ↔
      status = true ∧ ∃ raw, ResultBits p (((operand p x).mul (operand p y)).add (operand p z)) raw ∧
        out = publish caller dst (some (.fp p raw)) := by
  have h := reference_iff (policy := {}) (mem := {}) (typed (xs := triple x y z) form rfl) admit ready
  exact (known_iff h (fused_value form x y z)).trans (prescribed (.fp p) (Arithmetic.Floating.fma_iff p x y z))

end ViveProofs.Exports.Floating
