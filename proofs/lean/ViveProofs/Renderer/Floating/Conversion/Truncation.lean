-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Truncation
import ViveProofs.Arithmetic.Conversion.Path
import ViveProofs.Renderer.Floating.Hosted.Optimized
import ViveProofs.Renderer.Floating.Hosted.Projection
import Vive.Core.Reference.Provider.Attempt

namespace ViveProofs.Renderer.Floating.Conversion.Truncation
open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open Renderer.Floating.Hosted (OptimizedFile Emitted Environment visible visible_at optimized_bits)
open Arithmetic.Conversion (Publishes unary supply program arity)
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
  obtain ⟨p,ty,d,generic,_,valid,raw,form⟩ := c
  have args : Hosted.Arguments f.issued.proof (unary (.fp p x)) := by
    refine ⟨supply form.interface rfl (.fp (p:=p)),?_⟩
    intro i _ _ _ hit
    have lt := (Array.getElem?_eq_some_iff.mp hit).1
    change i < 2 at lt
    have cases_ : i = 0 ∨ i = 1 := by omega
    rcases cases_ with rfl | rfl <;> simp [unary] at hit
  obtain ⟨ok,slots,ran,post⟩ := program (extra:=0) (policy:={}) (m:={}) form.program args.toInputs
  change Publishes 1 ((tree p d generic).eval _) _ _ at post
  rw [tree_eval valid] at post
  refine ⟨ok,visible f.issued.proof.original.decl slots,⟨post.1,?_⟩,?_⟩
  · rw [visible_at (by rw [arity form.interface]; decide)]
    exact post.2
  intro flag actual after
  rw [optimized_bits (m:={}) (policy:={}) f args raw host]
  constructor
  · rintro ⟨q,out,found,run,rfl⟩
    cases Option.some.inj (found.symm.trans f.issued.proof.selected)
    obtain ⟨ret,_,same⟩ := (Provider.Execution.ordinary_iff ran).mp run
    cases ret
    exact ⟨rfl,rfl,same⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,_,f.issued.proof.selected,Provider.Execution.of_exec ran,rfl⟩

end ViveProofs.Renderer.Floating.Conversion.Truncation
