-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Preparation
import ViveProofs.Inference.Package.Workers.Linked
import ViveProofs.Inference.Package.Workers.Emitted

/-! The package compiler itself supplies all premises of worker
    placement. A successfully loaded external definition enters
    the consumer pipeline, and each solved request has its
    private physical procedure in the returned compiled map. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs Interface Prepared RequiredUnits memberName)
open Vive.Surface.Package.RequiredUnits (instanceSymbol)
open Effects.Package.Preparation (Stages Run)
open Templates (Occurrence)

def Finished (i : Inputs) (t : Stages) (out : Prepared) (p : Pipeline) :=
  ∃ first s q log, Placement i t.required p t.sources.targets t.physical first s q log out.compiled

theorem placed (h : Run i provider retain deps t out) (some_ : t.checked.pipeline = some p) : Finished i t out p := by
  obtain ⟨_,active,_⟩ := h.pipeline some_
  have clear : Clear t.sources.targets := fun k mark => by
    rw [Std.HashMap.contains_eq_isSome_getElem?,h.targets.reserved mark]
    rfl
  have put := h.materialize
  rw [some_] at put
  unfold Finished
  rw [h.compiled]
  exact materialize_workers h.physical clear active.pipeline put

structure Compilation (i : Inputs) (t : Stages) (out : Prepared) : Prop where
  loaded : Read i.scope i.localModules (entries i.scope) {} t.required i.occupied
  instances : ∀ p, t.checked.pipeline = some p → Finished i t out p
  localFiles : ∀ (disk : String) m, out.compiled[disk]? = some m →
    Owned i disk ∧ m.file = some disk ∧ m.declarations ≠ #[] ∧ m.dependencies = []
  idle : t.checked.pipeline = none → out.compiled = {}

theorem compilation (h : Run i provider retain deps t out) : Compilation i t out := by
  have ready := (materialized h.materialize).2
  refine ⟨(load_iff ..).mp h.required,fun _ => placed h,?_,?_⟩
  · intro disk m hit
    rw [h.compiled] at hit
    exact emitted_local ready hit
  · intro none_
    rw [none_] at ready
    rw [h.compiled,ready]

theorem prepare_workers (ok : Vive.Surface.Package.prepare i provider retain deps = .ok out) :
    ∃ t, Run i provider retain deps t out ∧ Compilation i t out := by
  obtain ⟨t,steps⟩ := Effects.Package.Preparation.stages ok
  exact ⟨t,steps,compilation steps⟩

theorem Placement.public_request (h : Placement i req p targets m first s q log ms)
    (mem : call ∈ q.templateCalls) (public_ : req.names.contains call.template.text) :
    ∃ a n f l disk d, Job p first s q log call a n f ∧
      WorkerFile i ms f (instanceSymbol (some i.consumer) n) l disk d ∧ LoweredBody i m req p targets f l d := by
  simpa only [physical,owner,public_,↓reduceIte] using h.request mem

private theorem supplied_row {row : String × ParsedModule} (h : Run i provider retain deps t out) (mem : row ∈ t.required.units) :
    row ∈ t.sources.sources := by
  obtain ⟨_,_,eq⟩ := Effects.Package.Preparation.local_units h.localUnits
  exact eq.symm ▸ Array.mem_append.mpr (.inl mem)

def Arrived (i : Inputs) (t : Stages) (out : Prepared) (m : Interface) (n : String)
    (d : Decl) (payload : Vive.Surface.Package.SourceScheme) (u : ParsedModule) (p : Pipeline) :=
  Imported i.scope t.required m n d payload u i.occupied ∧ (RequiredUnits.path m n i.occupied,u) ∈ t.sources.sources ∧
    t.checked.pipeline = some p ∧ Finished i t out p

theorem arrived (h : Run i provider retain deps t out) (received : Imported i.scope t.required m n d payload u i.occupied) :
    ∃ p, Arrived i t out m n d payload u p := by
  have source := supplied_row h received.source
  obtain ⟨_,p,_,used,_⟩ := h.active (Array.ne_empty_of_mem source)
  exact ⟨p,received,source,used,placed h used⟩

/-- The published source interval and all returned workers in
    the importing package come from the same preparation. -/
theorem prepared_consumer {key : String} (issue : Archive.Issued producer path text src d gap original)
    (check : Interface.fromApi producer.api = .ok m) (module_ : i.scope.modules[key]? = some m)
    (external : m.origin ∉ i.localModules) (ok : Vive.Surface.Package.prepare i provider retain deps = .ok out) :
    ∃ t d' payload u p, Run i provider retain deps t out ∧
      Archive.Rechecked producer m d.name.text (definition src gap) d' payload ∧ Arrived i t out m d.name.text d' payload u p := by
  obtain ⟨t,run,checked⟩ := prepare_workers ok
  obtain ⟨d',payload,u,read,input⟩ := transmitted issue check module_ external checked.loaded
  obtain ⟨p,ready⟩ := arrived run input
  exact ⟨t,d',payload,u,p,run,read,ready⟩

theorem Arrived.unit (e : Arrived i t out m n d payload u p) (h : Run i provider retain deps t out)
    (no : memberName m.package m.name d.name.text ∉ Effects.Package.Physical.names t.inputs) :
    (RequiredUnits.path m n i.occupied,u) ∈ p.units := by
  obtain ⟨decl,_,_,one,_,name,_⟩ := e.1.resolved.contract
  obtain ⟨_,pass,_⟩ := h.pipeline e.2.2.1
  rw [checked_units pass.pipeline]
  exact Effects.Package.Physical.singleton pass.forwards (Array.mem_append.mpr (.inl e.2.1)) one (by rw [name];exact no)

theorem scheme_name (pass : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p) (k : String) :
    (∃ s ∈ p.checked.numericSchemes, s.decl.name.text = k) ↔ k ∈ pub ∧ Templates.Declared units k := by
  obtain ⟨_,_,_,ok,after,_,same⟩ := Effects.pipeline pass
  rw [←same.schemes,(Effects.check_success.mp after).2]
  exact Templates.checkPrepared_scheme_name ok k

theorem Arrived.available (e : Arrived i t out m d.name.text d payload u p) (h : Run i provider retain deps t out)
    (no : memberName m.package m.name d.name.text ∉ Effects.Package.Physical.names t.inputs) :
    ∃ x ∈ p.checked.numericSchemes, x.decl.name.text = memberName m.package m.name d.name.text ∧ x.calls = #[] := by
  obtain ⟨_,pass,_⟩ := h.pipeline e.2.2.1
  have hit := e.unit h no
  rw [checked_units pass.pipeline] at hit
  obtain ⟨decl,f,b,one,c,key,_⟩ := e.1.resolved.contract
  have seen : ∃ x ∈ p.checked.numericSchemes, x.decl.name.text = memberName m.package m.name d.name.text := by
    rw [scheme_name pass.pipeline]
    exact ⟨Std.HashSet.mem_iff_contains.mpr e.1.bound,Templates.plan (RequiredUnits.path m d.name.text i.occupied) decl f b,_,hit,decl,by simp [one],key,
      by simp [Templates.described,c.candidate]⟩
  obtain ⟨x,found,name⟩ := seen
  exact ⟨x,found,name,pass.independent x found⟩

end ViveProofs.Inference.Package.Workers
