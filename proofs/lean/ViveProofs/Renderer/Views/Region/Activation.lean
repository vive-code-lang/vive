-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Finish
import ViveProofs.Renderer.Hosted.Dispatch

/-!
# Matching the complete worker at a guarded entry

An activation starts with the received Core arguments and their
physical C representation. The selected source invocation and
the helper have matching replies in both directions. Pushing
each source reply onto its suspended stack gives the same caller
relation as publishing the C carrier and leaving the worker.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.ViewC.Group (Member Image)
open Native.ViewC.Region (CheckedBody)
open Compiler.Correspondence.Region.Reference (stacked)
open Group (Current Stack Related)
open IEEE.Ambient (wordBits)
open C.Views.Region (inputs Call)
open Hosted (Matched)
open Interleaving (Confined)
open ViveProofs.Arithmetic.Ambient.Region (Sees visible)

def Fast (call : Call) (big : Bool) (env : C.Views.Ambient.Services σ) (st : σ) (out : C.Views.Program.Next) (last : σ) : Prop :=
  ∃ word, call.routine.exec ⟨some big,true⟩ call.args env.numeric st word last ∧ out = call.resume word

variable {p : Checked} {policy : RunPolicy} {unit : C.TranslationUnit}
  {extra : Native.ViewC.Group.ExternalRule p unit.definitions}
  {cfg : Native.ViewC.Group.Fields p root} {im : Image p root sym unit cfg extra} {f : Member p unit.definitions}
  {mode : Option (Native.ViewC.Projection.Body cfg f)} {r : C.Views.Region.Routine}
  {m : Memory} {args : Slots} {c : C.Views.Slots} {env : C.Views.Ambient.Services σ} {registry : Native.ViewC.Foreign.Catalog}
  (t : CheckedBody f r) (typed : Core.Typing.WellTyped p root notes)
  (cur : Current im notes policy scope m f origin pc s c loc mode)
  (stack : Stack im notes policy scope m f origin ks ls) (area : Confined scope initMem m)
  (accept : r.admits (inputs c m.regions))
include t typed cur stack area accept

theorem activation (called : loc = f.worker.entry) :
    Matched (Complete p policy (Native.ViewC.Ambient.serve registry env) ⟨f.proc,pc,s⟩ m st)
      (Fast ⟨r,c,m.regions,ls⟩ big env st) (fun a b => Related im notes policy scope initMem (stacked ks a) b) := by
  have attached := cur.live
  rw [called] at attached
  obtain ⟨_,_,_,fetch,_⟩ := Typed.site typed cur.typed.position.reached
  have zero := label t.isolated fetch attached
  have init := fresh t.isolated cur.history zero
  subst pc
  subst s
  obtain ⟨args,original,rfl⟩ := cur.received
  have shared : Projection.Shared f.proc.decl.args.length m (entrySlots f.proc args) c :=
    f.endpoint.arity.symm ▸ cur.published.prefix_
  have size := original.arity.trans f.endpoint.arity
  have spec := replies (policy := policy) (registry := registry) (st := st) (env := env) (big := big) original shared t accept
  constructor
  · intro next final done
    obtain ⟨answer,ran,eq⟩ := spec.forward done
    cases next with
    | next => contradiction
    | stop => exact ⟨_,⟨answer,ran,rfl⟩,resume t typed cur stack area size done eq⟩
  · rintro _ final ⟨answer,ran,rfl⟩
    obtain ⟨next,done,eq⟩ := spec.reverse ran
    cases next with
    | next => contradiction
    | stop stop mem => exact ⟨.stop stop mem,done,resume t typed cur stack area size done eq⟩

end ViveProofs.Renderer.Views.Region
