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
open Native.ViewC.Region (Target recipe)
open Compiler.Correspondence.Region.Reference (stacked)
open Group (Current Stack Related)
open IEEE.Ambient (wordBits)
open C.Views.Region (inputs Call)
open Hosted (Matched)
open Interleaving (Confined)
open ViveProofs.Arithmetic.Ambient.Region (Sees visible)

def Complete (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (f : Machine.Frame) (m : Memory) (st : σ) :
    Machine.Next → σ → Prop
  | .next ..,_ => False
  | .stop out mem,last => Provider.Execution p policy oracle f [] m st out mem last

def Fast (call : Call) (big : Bool) (env : C.Views.Ambient.Services σ) (st : σ) (out : C.Views.Program.Next) (last : σ) : Prop :=
  ∃ word, call.kernel.data.publishes ⟨some big,true⟩ call.args env.numeric st word last ∧ out = call.resume word

variable {p : Checked} {policy : RunPolicy} {unit : C.TranslationUnit}
  {extra : Native.ViewC.Group.ExternalRule p unit.definitions}
  {cfg : Native.ViewC.Group.Fields p root} {im : Image p root sym unit cfg extra} {f : Member p unit.definitions}
  {mode : Option (Native.ViewC.Projection.Body cfg f)} {e : C.Views.Region.Entry whole f.worker.name}
  {m : Memory} {args : Slots} {c : C.Views.Slots} {env : C.Views.Ambient.Services σ} {registry : Native.ViewC.Foreign.Catalog}
  (t : Target f e) (typed : Core.Typing.WellTyped p root notes)
  (cur : Current im notes policy scope m f origin pc s c loc mode)
  (stack : Stack im notes policy scope m f origin ks ls) (area : Confined scope initMem m)
  (accept : e.kernel.shape.admits (inputs c m.regions))
include t typed cur stack area accept

theorem activation (called : loc = f.worker.entry) :
    Matched (Complete p policy (Native.ViewC.Ambient.serve registry env) ⟨f.proc,pc,s⟩ m st)
      (Fast ⟨e.kernel,c,m.regions,ls⟩ big env st) (fun a b => Related im notes policy scope initMem (stacked ks a) b) := by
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
  have equal := received_args t.source.code.aligned original shared
  have data : Inputs e.kernel.data (inputs c m.regions) (views args) m :=
    ⟨rfl,fun l hl => (descriptors t.source.code.aligned original shared (t.slots.1 l hl)).1,
      fun l hl => (descriptors t.source.code.aligned original shared (t.slots.1 l hl)).2⟩
  let oracle := Native.ViewC.Ambient.serve registry env
  have iff_ (out mem last) :
      Sees p policy oracle f.proc 0 (entrySlots f.proc args) m st out mem last ↔
        Produces e.kernel ⟨some big,true⟩ (inputs c m.regions) (views args) m env.numeric st out mem last := by
    have eq := equivalent (host := env.numeric) (oracle := oracle) (policy := policy)
      (big := big) (st := st) (out := out) (mem := mem) (last := last) t.source e.agrees rfl data accept
    change Sees p policy oracle f.proc 0 (entrySlots f.proc ((recipe e.kernel.data).arguments (given args c m))) m st out mem last ↔ _ at eq
    rwa [←equal] at eq
  constructor
  · intro next final done
    cases next with
    | next => contradiction
    | stop stop mem =>
      obtain ⟨v,computed,seen,mem_⟩ := (iff_ (visible _ stop) mem final).mp ⟨stop,done,rfl⟩
      subst mem
      exact ⟨_,⟨wordBits v,⟨v,computed,rfl⟩,rfl⟩,resume t typed cur stack area equal done seen⟩
  · rintro _ final ⟨_,⟨v,ran,rfl⟩,rfl⟩
    obtain ⟨stop,done,seen⟩ := (iff_ _ m final).mpr ⟨v,ran,rfl,rfl⟩
    exact ⟨.stop stop m,done,resume t typed cur stack area equal done seen⟩

end ViveProofs.Renderer.Views.Region
