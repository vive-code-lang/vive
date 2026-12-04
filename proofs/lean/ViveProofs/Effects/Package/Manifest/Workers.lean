-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Windows
import ViveProofs.Effects.Package.Manifest.Schemes
import ViveProofs.Effects.Package.Consumer.Documents
import ViveProofs.Effects.Package.Grants.Requests
import ViveProofs.Inference.Package.Workers.Publication

/-! From the contents of a manifest-selected file to the required
    numeric scheme seen in the consumer's compiled package. A
    self-contained template uses the document at its own origin. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open Inference.Package (Region definition text_iff)
open Inference.Package.Archive (Issued Rechecked Wanted)
open Inference.Package.Workers (Arrived)
open Consumer (Deliver)
open ViveProofs.Json (field?)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

theorem PublishedScheme.issued (h : PublishedScheme m file u d) (read : Read true file.disk path file.contents u)
    (found : d ∈ u.declarations) : ∃ gap original, Issued m file.disk file.contents u d gap original := by
  obtain ⟨_,t,⟨isolated,src,fn,b,c,check⟩,hit⟩ := h
  obtain ⟨pre,gap,post,rect⟩ := Region.of_window (read.window found c.2.1 ⟨fn,c.1,c.2.2.1.2.2⟩)
  have text := (text_iff file.disk _ _ _ _).mpr src
  have same := Except.ok.inj (text.symm.trans (rect.copy u file.disk))
  exact ⟨gap,t,⟨found,⟨pre,post,rect⟩,isolated,same,fn,b,c,check⟩,hit⟩

theorem Captured.issued_header (cap : Captured o pkg ordinary specs docs trace i) (member : file ∈ i.units)
    (read : file.parsed = some u) (seen : d ∈ u.declarations) (wanted : Wanted true d) :
    ∃ m ∈ i.modules, m.origin = pkg ++ "/" ++ file.module ∧ ∃ gap original, Issued m file.disk file.contents u d gap original := by
  obtain ⟨m,mem,owner,found⟩ := cap.published member read seen wanted
  obtain ⟨_,_,input_⟩ := cap.file_read member read
  obtain ⟨_,issuer,name,_⟩ := cap.lexical.owners _ member _ owner
  exact ⟨m,mem,by simp [Interface.origin,issuer,name],found.issued input_ seen⟩

def Available (m : Interface) (n : String) (src : ParsedModule) (p : Pipeline) :=
  (RequiredUnits.path m n,src) ∈ p.units ∧
  ∃ x ∈ p.checked.numericSchemes, x.decl.name.text = key m n ∧ x.calls = #[]

theorem input_workers (read : runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (produce : prepare i provider retain deps = .ok out)
    (read' : runtime.Returns (inputFiles dir' pkg' ordinary' specs' docs' choices' overlay') j)
    (accept : prepare j provider' retain' deps' = .ok out')
    (member : file ∈ i.units) (parsed : file.parsed = some u) (decl : d ∈ u.declarations) (want : Wanted true d)
    (sent : Deliver ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical (pkg ++ "/" ++ file.module)) :
    ∃ m ∈ i.modules, ∃ recv doc gap original, m.origin = pkg ++ "/" ++ file.module ∧
      Issued m file.disk file.contents u d gap original ∧ field? out.logical m.origin = some doc ∧
      Interface.fromApi doc = .ok recv ∧ Known j.scope recv ∧ ∃ t next payload unit pipeline,
        Preparation.Run j provider' retain' deps' t out' ∧ Rechecked m recv d.name.text (definition u gap) next payload ∧
          Arrived j t out' recv d.name.text next payload unit pipeline ∧ Available recv d.name.text unit pipeline := by
  obtain ⟨_,_,source_⟩ := input_files read
  obtain ⟨_,_,target_⟩ := input_files read'
  obtain ⟨_,run⟩ := Preparation.stages produce
  obtain ⟨m,mem,origin_,gap,t,issued_⟩ := source_.issued_header member parsed decl want
  rw [←origin_] at sent
  have chosen := Emission.selects mem (Emission.owned source_.exported.2.1.loaded mem)
  have field := Consumer.emitted source_ run mem
  have received := sent.2
  rw [Inventory.document?,if_pos (source_.own mem),field] at received
  obtain ⟨recv,load,lookup⟩ := target_.available sent.1 received
  have key_ := (Inference.Package.Nominal.snapshot load).origin
  have external_ : recv.origin ∉ j.localModules := by
    rw [key_,Inference.Package.Workers.local_iff]
    rintro ⟨a,local_,addr⟩
    exact sent.1 (addr ▸ target_.own local_)
  have known : Known j.scope recv := by rw [Known,key_]; exact lookup
  obtain ⟨step,next,stored,z,p,run',checked,got⟩ :=
    Inference.Package.Workers.package_transfer produce chosen issued_ field load lookup external_ accept
  have fresh := Grants.external_fresh (n := next.name.text) target_ run' known external_
  refine ⟨m,mem,recv,_,gap,t,origin_,issued_,field,load,known,step,next,stored,z,p,run',checked,got,got.unit run' fresh,?_⟩
  rw [←checked.name] at got ⊢
  exact got.available run' fresh

end ViveProofs.Effects.Package.Manifest
