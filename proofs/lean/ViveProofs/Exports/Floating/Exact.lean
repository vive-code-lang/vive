-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Formula
import ViveProofs.Arithmetic.Conversion.Truncation
import ViveProofs.Arithmetic.Order.Boolean

/-! The formula matches below describe complete public C results
for typed IEEE comparisons and checked integer conversions. The selected
graph and the parsed wrapper belong to the same artifact. A wrapper
without the control check requires no numerical host assumptions. -/

namespace ViveProofs.Exports.Floating
open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion (Verified inputs)
open Arithmetic.Conversion (unary)
variable {c : Artifact source name product}

def checkedInteger (p : Precision) (d : IntDomain) (x : Raw p) : Option Datum :=
  ((Vive.IEEE.Ambient.integral (Vive.IEEE.decode p x)).bind (Arithmetic.checked d)).map fun n =>
    if d == .octet then .octet (intWord n).toUInt8 else .word (intWord n)

theorem truncated_iff (form : Verified source c.original (Arithmetic.Conversion.Truncation.schema p ty d))
    (valid : Arithmetic.Representable d) (x : Raw p) (raw : c.call.adapter.strict = false)
    (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl platform [.fp p x] dst caller fuel = .returned status out) ↔
      Published caller dst (checkedInteger p d x) status out := by
  have legal := typed (xs := [.fp p x]) form rfl
  apply known_iff (unguarded_iff (policy:={}) (mem:={}) legal raw ready)
  apply formula form legal
  change (Arithmetic.Conversion.Truncation.tree p d).eval (inputs (unary (.fp p x))) = _
  rw [Arithmetic.Conversion.Truncation.tree_eval valid]
  unfold Arithmetic.Conversion.Truncation.truncated checkedInteger
  cases (Vive.IEEE.Ambient.integral (Vive.IEEE.decode p x)).bind (Arithmetic.checked d)
  · rfl
  · simp [integerValue,Datum.value]
    split <;> rfl

theorem comparison_iff (form : Verified source c.original (Arithmetic.Order.Boolean.schema p cmp generic))
    (x y : Raw p) (raw : c.call.adapter.strict = false) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl platform [.fp p x,.fp p y] dst caller fuel = .returned status out) ↔
      Published caller dst (some (.word (if Arithmetic.Order.Boolean.truth p cmp x y then 1 else 0))) status out := by
  have legal := typed (xs := [.fp p x,.fp p y]) form rfl
  apply known_iff (unguarded_iff (policy:={}) (mem:={}) legal raw ready)
  apply formula form legal
  exact Arithmetic.Order.Boolean.computes p cmp generic x y

open Arithmetic.Order.Boolean in
theorem unary_comparison_iff (form : Verified source c.original (unarySchema p cmp generic operand))
    (x : Raw p) (raw : c.call.adapter.strict = false) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl platform [.fp p x] dst caller fuel = .returned status out) ↔
      Published caller dst (some (.word (if truth p cmp x (operand.bits p x) then 1 else 0))) status out := by
  have legal := typed (xs := [.fp p x]) form rfl
  apply known_iff (unguarded_iff (policy:={}) (mem:={}) legal raw ready)
  apply formula form legal
  exact unary_computes p cmp generic operand x

end ViveProofs.Exports.Floating
