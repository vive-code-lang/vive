-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Conversion.Deterministic
import ViveProofs.Arithmetic.Order.Boolean

namespace ViveProofs.Renderer.Floating.Conversion.Order

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion (Verified)
open Vive.IEEE (Precision Raw)
open Renderer.Floating.Hosted (OptimizedFile Emitted Environment)
open Arithmetic.Conversion (unary)
open Arithmetic.Order.Boolean (schema computes pairSlots truth unarySchema unary_computes)
open Vive.Surface (Comparison)

structure Certificate (f : OptimizedFile files name) (cmp : Comparison) where
  precision : Precision
  generic : Bool
  raw : f.issued.artifact.image.primitives = []
  form : Verified f.translation.selected.graph f.issued.proof.original (schema precision cmp generic)

def certify (f : OptimizedFile files name) (cmp : Comparison) : Option (Certificate f cmp) := do
  let q := f.issued.proof.original
  let src ← q.decl.args.head?
  let .fp p := src.ty | none
  if h : f.issued.artifact.image.primitives.isEmpty then
    [false,true].findSome? fun generic => do
      let form ← (schema p cmp generic).program? f.translation.selected.graph q
      return ⟨p,generic,by simpa using h,form⟩
  else none

/-- Every bit pattern has a unique, successful modeled C outcome. -/
theorem emitted {root : String} {f : OptimizedFile files root} (c : Certificate f cmp)
    (host : Environment f.translation.selected.graph σ) (state : σ) (x y : Raw c.precision) :
    ∃ values : Slots, values[2]! = some (.word (if truth c.precision cmp x y then 1 else 0)) ∧
      ∀ flag actual after, Emitted f.lowering root f.issued.artifact.image.proc.decl platform host
        (pairSlots c.precision x y) state flag actual after ↔ flag = true ∧ actual = values ∧ after = state := by
  have args : Hosted.Arguments f.issued.proof (pairSlots c.precision x y) :=
    patterns c.form.interface rfl [x,y] rfl
  obtain ⟨_,values,pub,done⟩ := emitted_tree (platform:=platform) c.form c.raw args host state
  rw [computes] at pub
  obtain ⟨rfl,stored⟩ := pub
  exact ⟨values,stored rfl,done⟩

/-- One input determines the entire worker result, including unordered cases. -/
theorem unary_emitted {root : String} {f : OptimizedFile files root}
    (form : Verified f.translation.selected.graph f.issued.proof.original (unarySchema p cmp generic operand))
    (raw : f.issued.artifact.image.primitives = [])
    (host : Environment f.translation.selected.graph σ) (state : σ) (x : Raw p) :
    ∃ values : Slots, values[1]! = some (.word (if truth p cmp x (operand.bits p x) then 1 else 0)) ∧
      ∀ flag actual after, Emitted f.lowering root f.issued.artifact.image.proc.decl platform host
        (unary (.fp p x)) state flag actual after ↔ flag = true ∧ actual = values ∧ after = state := by
  have args : Hosted.Arguments f.issued.proof (unary (.fp p x)) := patterns form.interface rfl [x] rfl
  obtain ⟨_,values,pub,done⟩ := emitted_tree (platform:=platform) form raw args host state
  rw [unary_computes] at pub
  obtain ⟨rfl,stored⟩ := pub
  exact ⟨values,stored rfl,done⟩

end ViveProofs.Renderer.Floating.Conversion.Order
