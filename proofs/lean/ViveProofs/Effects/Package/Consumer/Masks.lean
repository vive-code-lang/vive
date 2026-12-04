-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Documents
import ViveProofs.Effects.Package.Grants.Masks

/-! The installed physical signatures in a source package and
    a consumer of its public module share the exact grant array.
    The effect identity depends only on the delivered module. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Inference.Package.Implementation.Transfer (offered)
open Manifest (Captured Observation Trace)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M} {trace trace' : Trace M} {n : String}

structure SharedMask (env target : TypeEnv) (m recv : Interface) (n : String) (hdr entry : Member) (a b : FunctionType) : Prop where
  address : key recv n = key m n
  stored : recv.members[n]? = some entry
  visible : entry.public
  sent : env.signatures[key m n]? = some a
  received : target.signatures[key m n]? = some b
  declared : a.effects = Transport.effects hdr
  copied : Transport.effects entry = a.effects
  installed : b.effects = a.effects
  legal : Mask a.effects

theorem share (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (target : Captured o pkg' ordinary' specs' docs' trace' j) (consume : Preparation.Run j provider' retain' deps' u out')
    (mem : m ∈ i.modules) (load : Delivery j out.logical m recv doc) (slot : m.members[n]? = some hdr)
    (pub : hdr.public) (legal : Grants.Legal hdr.effects) :
    ∃ entry a b, SharedMask t.checked.env u.checked.env m recv n hdr entry a b := by
  obtain ⟨_,_,send⟩ := offered cap run mem slot pub
  obtain ⟨entry,read⟩ := send.reloaded load.emitted load.read
  have copy := read.copied.header
  have name_ : entry.name.text = n := copy.name.trans (declaration cap mem slot pub).1
  have pub' : entry.public := copy.public.symm ▸ pub
  have slot' := read.stored.1
  rw [name_] at slot'
  have grant : Transport.effects entry = Transport.effects hdr := copy.effects
  have legal' : Mask (Transport.effects entry) := grant.symm ▸ legal
  obtain ⟨a,orig,mask_⟩ := Grants.storage cap run (cap.exported.2.1.loaded _ mem) slot pub legal
  obtain ⟨b,next,mask'⟩ := Grants.storage target consume load.registered slot' pub' legal'
  have addr : key recv n = key m n := by simp [key,read.package,read.module_]
  rw [addr] at next
  exact ⟨entry,a,b,addr,slot',pub',orig,next,mask_,grant.trans mask_.symm,(mask'.trans grant).trans mask_.symm,mask_.symm ▸ legal⟩

theorem package_masks (source : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (produce : prepare i provider retain deps = .ok out) (supplied : Grants.FromSource docs)
    (target : Manifest.runtime.Returns (inputFiles dir' pkg' ordinary' specs' docs' choices' overlay') j)
    (consume : prepare j provider' retain' deps' = .ok out') :
    ∃ t u, Preparation.Run i provider retain deps t out ∧ Preparation.Run j provider' retain' deps' u out' ∧
      ∀ m ∈ i.modules, Deliver ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical m.origin →
        ∃ recv doc, Delivery j out.logical m recv doc ∧ ∀ (n : String) hdr, m.members[n]? = some hdr → hdr.public →
          ∃ entry a b, SharedMask t.checked.env u.checked.env m recv n hdr entry a b := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files source
  obtain ⟨_,_,dst⟩ := Manifest.input_files target
  obtain ⟨t,run⟩ := Preparation.stages produce
  obtain ⟨u,run'⟩ := Preparation.stages consume
  refine ⟨t,u,run,run',?_⟩
  intro m mem seen
  obtain ⟨recv,doc,got⟩ := delivery cap run dst mem seen
  have valid := Grants.valid cap supplied.imports (cap.exported.2.1.loaded _ mem)
  exact ⟨recv,doc,got,fun n hdr slot pub => share cap run dst run' mem got slot pub (valid n hdr slot pub)⟩

end ViveProofs.Effects.Package.Consumer
