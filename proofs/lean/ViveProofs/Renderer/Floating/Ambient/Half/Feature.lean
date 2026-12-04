-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header.Half
import ViveProofs.Renderer.Floating.Ambient.Half

/-!
# Refusal under an inspected compiler capability

With the feature selection recovered from the supplied header,
the C cast returns false exactly when the driver lacks binary16
or a widening operand exceeds its domain. Neither refusal publishes
a field or changes the floating environment. The statement is
independent of the cast implementation used when enabled.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Half

open Vive.IEEE.Ambient (Supplied)
open Vive.IEEE.Ambient.Half (Cast Convert)
open Vive.C.Floating.Header.Half (Binding)
open Vive.C.Floating.Ambient.Half (Adapter)
open Vive.C.Floating.Ambient (capture)
open Formula (Writable)

variable (b : Binding p config primary half) (convert : Convert σ) {a : Adapter}

theorem denied (valid : Supplied a.method.inputs xs) (arg : capture store 0 a.method.inputs = some xs)
    (dst : Writable store a.method.inputs.length a.method.outputs) :
    a.Run (b.backend convert) store pre false next post ↔
      (¬(config.mantissa = some 11 ∧ config.maxExponent = some 16) ∨ a.method.accepts (xs.headD 0) = false) ∧
        next = store ∧ post = pre := by
  have no : (b.backend convert).isNone ↔ ¬(config.mantissa = some 11 ∧ config.maxExponent = some 16) := by
    rw [b.available]
    split <;> simp_all
  rw [effects_iff arg dst]
  constructor
  · rintro ⟨ys,exec,status,rfl⟩
    cases ys <;> try contradiction
    obtain ⟨_,why,eq⟩ := Arithmetic.Ambient.Half.refusal.mp exec
    rw [no] at why
    exact ⟨why,rfl,eq⟩
  · rintro ⟨why,rfl,rfl⟩
    rw [← no] at why
    exact ⟨none,Arithmetic.Ambient.Half.refusal.mpr ⟨valid,why,rfl⟩,rfl,rfl⟩

end ViveProofs.Renderer.Floating.Ambient.Half
