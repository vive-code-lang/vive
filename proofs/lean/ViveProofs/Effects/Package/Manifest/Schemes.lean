-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Capture
import ViveProofs.Effects.Package.Manifest.Reserved

/-! Every numeric definition in a loaded source file has its
    isolated, checked payload in the owning module. Its name
    is reserved in the module's physical and logical tables. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open Inference.Package (Payload)
open Inference.Package.Archive (Wanted)
open Std (HashMap)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

theorem Step.issued (h : Step o r mode file a e b) : RecordsSchemes e.file.parsed e.file.disk e.file.contents b.catalog := by
  rw [h.result,h.checked.disk]
  exact h.checked.issued

theorem Steps.issued (h : Steps o r a req es b) (member : e ∈ es) : RecordsSchemes e.file.parsed e.file.disk e.file.contents b.catalog := by
  induction h with
  | nil => cases member
  | cons one more ih =>
    rcases List.mem_cons.mp member with rfl|hit
    · exact one.issued.later more.catalog
    · exact ih hit

theorem Admitted.issued (h : Admitted o r b) (member : e ∈ b.events) : RecordsSchemes e.file.parsed e.file.disk e.file.contents b.catalog := by
  obtain ⟨_,_,_,_,steps,finish⟩ := h
  obtain ⟨_,ext,_⟩ := completed finish
  exact (steps.issued member).later ext

theorem Admitted.reserved (h : Admitted o r b) {n : String} (slot : n ∈ b.catalog.schemes) : Reserved b.catalog n := by
  obtain ⟨_,_,_,_,_,done_⟩ := h
  exact Manifest.reserved done_ slot

theorem Reserved.closed (name : Reserved m n) (h : Closed s m out) : Reserved out n := by
  have absent : n ∉ out.members := by
    intro member
    rcases ((h.member _ _).mp (HashMap.getElem?_eq_some_getElem (h' := member))).declared with yes|yes
    · exact name.1 yes
    · exact name.2.2.2 yes
  refine ⟨absent,?_⟩
  rw [h.header]
  exact name.2

def PublishedScheme (owner : Interface) (file : InputFile) (u : ParsedModule) (d : Decl) :=
  Reserved owner d.name.text ∧ ∃ t, Payload file.disk (Authoring.Document.ofString file.contents) u d t ∧
    owner.schemes[d.name.text]? = some t

theorem Captured.published (cap : Captured o pkg ordinary specs docs trace i) (member : file ∈ i.units)
    (read : file.parsed = some u) (decl : d ∈ u.declarations) (wanted : Wanted true d) :
    ∃ m ∈ i.modules, i.scope.module? file.module = .ok m ∧ PublishedScheme m file u d := by
  obtain ⟨b,src,e,event,rfl,_,m,mem,_,lookup,done_⟩ := cap.file_owner member
  have admitted := cap.catalog.admitted _ src
  obtain ⟨s,ok,hit⟩ := admitted.issued event _ read _ decl wanted
  have name := admitted.reserved (n := d.name.text) (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit])
  exact ⟨m,mem,lookup,name.closed done_,s,ok,by rw [done_.header]; exact hit⟩

theorem input_schemes (read : runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (member : file ∈ i.units) (parsed : file.parsed = some u) (decl : d ∈ u.declarations) (wanted : Wanted true d) :
    ∃ m ∈ i.modules, i.scope.module? file.module = .ok m ∧ PublishedScheme m file u d := by
  obtain ⟨_,_,cap⟩ := input_files read
  exact cap.published member parsed decl wanted

end ViveProofs.Effects.Package.Manifest
