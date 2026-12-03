-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Header
import ViveProofs.Effects.Package.Types.Prepared
import ViveProofs.Inference.Package.Implementation.Transfer.Member

/-! A separate consumer resolves the published signature in its own
    registry, installs it at the same physical symbol, and checks
    the ordered types, modes, result and loans there. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Inference.Package.Implementation (prepared_table)
open Inference.Package.Implementation.Transfer (Offered Received offered)
open ViveProofs.Json (field?)

structure Imported (producer : Inputs) (env : TypeEnv) (doc : Lean.Json) (m : Interface) (n : String)
    (f : Member) (scope : Scope) (recv : Interface) (entry : Member) (sig physical : FunctionType) : Prop where
  sent : Offered producer.scope env doc m n f sig physical
  received : Received producer.scope m (Inference.Package.Implementation.Transfer.published env m n f) sig recv entry
  name : entry.name.text = n
  address : key recv n = key m n
  resolved : resolvedSignature scope recv entry = .ok sig

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {n : String}

theorem reload (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (mem : m ∈ i.modules) (slot : m.members[n]? = some f) (pub : f.public)
    (send : field? out.logical m.origin = some doc) (load : Interface.fromApi doc = .ok recv)
    (coh : Coherent scope) (providers : Supplies i.scope scope m) :
    ∃ entry sig phys, Imported i t.checked.env out.logical m n f scope recv entry sig phys := by
  obtain ⟨sig,phys,offer⟩ := offered cap run mem slot pub
  obtain ⟨entry,recvd⟩ := offer.reloaded send load
  have copy := Inference.Package.Nominal.received cap run mem send load
  have ready : Ready i.scope scope m recv :=
    ⟨cap.exported.1,coh,fun _ k => Inference.Package.Nominal.acquired_keys cap k,copy,cap.exported.2.1.loaded _ mem,providers⟩
  have hdr := ready.header (flat cap mem) (used cap mem slot pub) offer.checked.header
  refine ⟨entry,sig,phys,offer,recvd,?_,by simp [key,copy.package,copy.name],recvd.copied.resolves hdr⟩
  exact recvd.copied.header.name.trans (declaration cap mem slot pub).1

theorem Imported.installed (h : Imported i env doc m n f j.scope recv entry sig phys)
    (cap : Manifest.Captured o pkg ordinary specs docs trace j) (run : Preparation.Run j provider retain deps u out)
    (reg : Known j.scope recv) : Types.Compared j.scope u recv n entry sig := by
  have slot := h.received.stored.1
  rw [h.name] at slot
  obtain ⟨old,actual,hdr,got,info⟩ := prepared_table cap run recv reg n entry slot
  cases Except.ok.inj (h.resolved.symm.trans (Headers.resolved_iff.mpr info.header))
  exact ⟨actual,hdr,got,info⟩

def Transferred (i : Inputs) (t : Preparation.Stages) (doc : Lean.Json) (j : Inputs) (u : Preparation.Stages)
    (m : Interface) (n : String) (f : Member) (recv : Interface) :=
  ∃ entry sig physical, Imported i t.checked.env doc m n f j.scope recv entry sig physical ∧
    t.imported.env.signatures[key m n]? = some sig ∧ Types.Compared j.scope u recv n entry sig

theorem transfer (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (cap' : Manifest.Captured o pkg' ordinary' specs' docs' trace' j) (run' : Preparation.Run j provider' retain' deps' u out')
    (mem : m ∈ i.modules) (slot : m.members[n]? = some f) (pub : f.public)
    (send : field? out.logical m.origin = some doc) (load : Interface.fromApi doc = .ok recv)
    (here : Known j.scope recv) (providers : Supplies i.scope j.scope m) :
    Transferred i t out.logical j u m n f recv := by
  obtain ⟨entry,sig,phys,h⟩ := reload cap run mem slot pub send load cap'.exported.1 providers
  obtain ⟨old,_,hdr,_,info⟩ := prepared_table cap run m (cap.exported.2.1.loaded _ mem) n f slot
  cases Except.ok.inj ((Headers.resolved_iff.mpr h.sent.checked.header).symm.trans (Headers.resolved_iff.mpr info.header))
  exact ⟨entry,sig,phys,h,hdr,h.installed cap' run' here⟩

theorem input_transfer (source : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (produce : prepare i provider retain deps = .ok out)
    (target : Manifest.runtime.Returns (inputFiles dir' pkg' ordinary' specs' docs' choices' overlay') j)
    (consume : prepare j provider' retain' deps' = .ok out') :
    ∃ t u, Preparation.Run i provider retain deps t out ∧ Preparation.Run j provider' retain' deps' u out' ∧
      ∀ m ∈ i.modules, Supplies i.scope j.scope m → ∀ doc recv, field? out.logical m.origin = some doc →
        Interface.fromApi doc = .ok recv → Known j.scope recv → ∀ (n : String) f, m.members[n]? = some f → f.public →
          Transferred i t out.logical j u m n f recv := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files source
  obtain ⟨_,_,cap'⟩ := Manifest.input_files target
  obtain ⟨t,run⟩ := Preparation.stages produce
  obtain ⟨u,run'⟩ := Preparation.stages consume
  exact ⟨t,u,run,run',fun _ mem providers _ _ send load here _ _ slot pub => transfer cap run cap' run' mem slot pub send load here providers⟩

end ViveProofs.Effects.Package.Consumer
