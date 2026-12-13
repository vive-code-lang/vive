-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Truncation
import ViveProofs.Renderer.Floating.Conversion.Deterministic

namespace ViveProofs.Renderer.Floating.Conversion.Truncation
open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open Renderer.Floating.Hosted (OptimizedFile Emitted Environment)
open Arithmetic.Conversion (Publishes unary)
open Arithmetic.Conversion.Truncation (tree tree_eval schema truncated)
open Arithmetic (Representable)

structure Certificate (f : OptimizedFile files name) where
  precision : Precision
  output : Ty
  domain : IntDomain
  generic : Bool
  interval : output.intDomain? = some domain
  valid : Representable domain
  raw : f.issued.artifact.image.primitives = []
  form : Verified f.translation.selected.graph f.issued.proof.original (schema precision output domain generic)

/-- Recover the destination interval from the selected signature and
    check the formula on its original instructions and callees. -/
def certify (f : OptimizedFile files name) : Option (Certificate f) := do
  let q := f.issued.proof.original
  let [src,dst] := q.decl.args | none
  let .fp p := src.ty | none
  let ⟨d,dom⟩ ← dst.ty.intDomain?.attach
  if h : Native.ScalarC.Workers.ValidDomain d ∧ f.issued.artifact.image.primitives.isEmpty then
    [false,true].findSome? fun generic => do
      let form ← (schema p dst.ty d generic).program? f.translation.selected.graph q
      return ⟨p,dst.ty,d,generic,dom,h.1,by simpa using h.2,form⟩
  else none

/-- A match in the original graph fixes both the completed C worker
    outcome and the exact stored integer on success. -/
theorem emitted {root : String} {f : OptimizedFile files root} (c : Certificate f)
    (host : Environment f.translation.selected.graph σ) (state : σ) (x : Raw c.precision) :
    ∃ ok values, Publishes 1 (truncated c.precision c.domain x) ok values ∧ ∀ flag actual after,
      Emitted f.lowering root f.issued.artifact.image.proc.decl platform host (unary (.fp c.precision x)) state flag actual after ↔
        flag = ok ∧ actual = values ∧ after = state := by
  have args : Hosted.Arguments f.issued.proof (unary (.fp c.precision x)) :=
    patterns c.form.interface rfl [x] rfl
  obtain ⟨ok,values,pub,done⟩ := emitted_tree (platform:=platform) c.form c.raw args host state
  change Publishes 1 ((tree c.precision c.domain c.generic).eval _) _ _ at pub
  rw [tree_eval c.valid] at pub
  exact ⟨ok,values,pub,done⟩

end ViveProofs.Renderer.Floating.Conversion.Truncation
