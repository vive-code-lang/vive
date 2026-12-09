-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Capture

/-! Every public terminal has a source declaration in an accepted
    local file or a member in a decoded external module. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

def Read (body : Bool) (file path text : String) (u : ParsedModule) :=
  if body then parseModule file text .implementation = .ok u ∨
    ∃ frame, readModuleParts file text (some path) .implementation = .ok ⟨u,frame⟩
  else parseModule file text .interface = .ok u

theorem Parsed.read (run : Parsed file path text val frame) (eq : val = some u) : Read true file path text u := by
  cases run with
  | ordinary _ got => cases eq; exact .inl got
  | mixed _ got =>
    split at eq <;> try contradiction
    cases eq
    exact .inr ⟨_,got⟩

theorem Admitted.read (h : Admitted o r b) (src : From b body u) :
    ∃ file path text, o.Returns (r.read file) (path,text) ∧ Read body file path text u := by
  cases src with
  | @contract head has =>
    obtain ⟨payload,parsed⟩ := h.header.2 head has
    exact ⟨head.disk,head.path,head.text,payload,parsed⟩
  | @source e _ mem got =>
    obtain ⟨⟨mode,name⟩,_,_,input_⟩ := h.events.arrays.mem_right (show e ∈ b.events.toArray by simpa using mem)
    cases mode
    · cases got.symm.trans input_.2
    · exact ⟨name,e.path,e.file.contents,input_.1,input_.2.read got⟩

theorem located (begin_ : Opened runtime dir pkg specs choices overlay r templates dep) (h : Admitted runtime r b) (src : From b body u) :
    ∃ file path text, Located runtime overlay r.root file path text ∧ Read body file path text u := by
  obtain ⟨file,path,text,fetch,parse_⟩ := h.read src
  exact ⟨file,path,text,begin_.located fetch,parse_⟩

def Origin (docs : List Lean.Json) (bs : List Bundle) (owner : Interface) (target : Member) :=
  (∃ b ∈ bs, b.catalog = owner ∧ ∃ body u, From b body u ∧ Collection.SourceMember body u target) ∨ Archived docs owner

theorem Captured.origin {n : String} (c : Captured o pkg ordinary specs docs t out) (owner : Known t.scope m)
    (found : m.members[n]? = some f) (pub : f.public) : Origin docs t.bundles m f := by
  rcases c.known owner with ⟨b,mem,rfl⟩|external
  · exact .inl ⟨b,mem,rfl,((c.catalog.admitted _ mem).public pub).mp found |>.2⟩
  · exact .inr external

theorem Captured.module_order (c : Captured o pkg ordinary specs docs t out) :
    out.modules.toList.map Interface.name = specs.map ModuleSpec.name := by
  rw [←Array.toList_map,c.batch.labels,Array.toList_map,c.modules,←c.catalog.order]
  simp only [List.map_map]
  exact List.map_congr_left (fun _ b => (c.catalog.admitted _ b).address.2)

def names (s : ModuleSpec) := s.core.getD [] ++ s.surface.getD []

theorem Steps.labels (h : Steps o r a req es b) : (records es).map InputFile.disk = req.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    simp only [records,List.map_cons] at ih ⊢
    rw [ih,first.checked.disk]

theorem Admitted.labels (h : Admitted o r b) : (records b.events).map InputFile.disk = names b.spec := by
  obtain ⟨_,_,_,_,steps,_⟩ := h
  rw [steps.labels]
  simp [requests,slots,names,Function.comp_def]

theorem Captured.file_order (c : Captured o pkg ordinary specs docs t out) :
    out.units.toList.map InputFile.disk = specs.flatMap names := by
  rw [c.units_eq,←c.catalog.order,files,List.map_flatMap,List.flatMap_map]
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun _ b => (c.catalog.admitted _ b).labels))

end ViveProofs.Effects.Package.Manifest
