-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Derivation
import ViveProofs.Inference.Headers.Guarded.Grounding

/-! The discovery forest is a principal substitution for the
    source equations. Under grounded projections its instances
    are exactly the simultaneous ground typings of every source
    signature. A free class permits arbitrary types in this model. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery (reported)
open PrivateInputs (discover)

/-- A source assignment is an instance of the forest's substitution
    when a choice for each free class gives that assignment on all
    positions of the prepared signatures. -/
def Instance (q : Problem) (ds : Array Decl) (ρ : Family) := ∃ free, Realizes q ((discover q ds).resolve free) ρ

theorem Recognized.principal (syntax_ : Recognized (schema q) ds eqs) (cat : Catalog q) (tag : Tagged q)
    (populated : Compatible (schema q) ds eqs) : Models (schema q) ds eqs ρ ↔ Instance q ds ρ := by
  obtain ⟨cs,program,match_⟩ := syntax_.profile cat tag
  have models := match_.correspond cat
  have result := program.exact cat.frame.valid.bounded (models.exists_iff.mpr populated)
  rw [match_.models_iff cat]
  constructor
  · rintro ⟨σ,m,links⟩
    obtain ⟨τ,fit,same⟩ := result.complete σ m
    refine ⟨τ,?_⟩
    rw [←fit.resolve]
    exact fun a i ref => (same i (cat.slot_bound ref)).trans (links a i ref)
  · rintro ⟨free,links⟩
    exact ⟨_,result.sound _ (resolve_fits _ free),links⟩

theorem WellTyped.realized (h : WellTyped (schema q) ds ρ) (cat : Catalog q) (tag : Tagged q) :
    Instance q ds ρ := by
  obtain ⟨eqs,shape,ok⟩ := h.equations
  exact (shape.principal cat tag ⟨ρ,ok⟩).mp ok

theorem WellTyped.model (h : WellTyped (schema q) ds ρ) (cat : Catalog q) (tag : Tagged q)
    (shape : Recognized (schema q) ds eqs) (inh : Compatible (schema q) ds eqs) : Models (schema q) ds eqs ρ :=
  (shape.principal cat tag inh).mpr (h.realized cat tag)

/-- In this profile each receiver has a forced nominal type
    providing the selected field or Result payload. -/
def Covered (s : Schema) (ds : Array Decl) :=
  ∃ eqs, Recognized s ds eqs ∧ Compatible s ds eqs ∧ Grounded s ds eqs

theorem Covered.inhabited (h : Covered s ds) : ∃ ρ, WellTyped s ds ρ := by
  obtain ⟨_,shape,⟨ρ,m⟩,grounded⟩ := h
  exact ⟨ρ,grounded.typed shape m⟩

theorem Covered.principal (h : Covered (schema q) ds) (cat : Catalog q) (tag : Tagged q) :
    WellTyped (schema q) ds ρ ↔ Instance q ds ρ := by
  obtain ⟨_,shape,inh,grounded⟩ := h
  exact ⟨fun t => t.realized cat tag,fun i => grounded.typed shape ((shape.principal cat tag inh).mpr i)⟩

def Common (s : Schema) (ds : Array Decl) := Forces (WellTyped s ds)

theorem Covered.interprets (h : Covered (schema q) ds) (cat : Catalog q) (tag : Tagged q) :
    Headers.Interprets q ds (Common (schema q) ds) := by
  obtain ⟨eqs,shape,inh,grounded⟩ := h
  have same : Models (schema q) ds eqs = WellTyped (schema q) ds := by
    funext ρ
    exact propext ⟨grounded.typed shape,fun t => t.model cat tag shape inh⟩
  unfold Common
  rw [←same]
  exact shape.interprets cat tag inh

theorem Covered.free (h : Covered (schema q) ds) (cat : Catalog q) (tag : Tagged q)
    (ref : reference q a = some i) (unknown : reported (discover q ds) i = none) (t : Ty) :
    ∃ ρ, WellTyped (schema q) ds ρ ∧ ρ a = t := by
  let f := discover q ds
  let σ := f.resolve (fun _ => t)
  let ρ := project q σ
  have same := projection q σ
  refine ⟨ρ,(h.principal cat tag).mpr ⟨fun _ => t,same⟩,?_⟩
  change (cell f.nodes (f.find i).index).type = none at unknown
  exact (same _ _ ref).symm.trans (by simp [σ,Forest.resolve,unknown])

def Principal (s : Schema) (ds : Array Decl) := AnswerWith s ds (Common s ds)

theorem Covered.supplies (h : Covered (specification work env ts) (declarations work)) :
    Supplies work env ts (Principal (specification work env ts) (declarations work)) := by
  intro _ _ _ ok run
  rw [←prepared_schema ok] at h ⊢
  have cat := (prepared ok).catalog
  obtain ⟨_,read,ans⟩ := (h.interprets cat (prepared_tags ok)).installed cat
  cases (EStateM.Result.ok.inj (read.symm.trans run)).2
  exact ans

/-- Any assignment satisfying the source typing rules agrees with
    the actual installed types, including for unresolved receivers. -/
theorem installed_sound (ok : prepare work env ext ts = .ok checker)
    (run : privateInputs (declarations work) checker.problem = .ok () z)
    (h : WellTyped (specification work env ts) (declarations work) ρ) (seen : readPosition z a = some t) :
    ρ a = t := by
  obtain ⟨eqs,shape,m⟩ := h.equations
  obtain ⟨_,same,answers⟩ := prepared_inputs ok shape ⟨ρ,m⟩
  cases (EStateM.Result.ok.inj (same.symm.trans run)).2
  rcases (answers a t).mp seen with written | ⟨_,_,forced⟩
  · exact h.1 _ _ written
  · exact forced ρ m

/-- Choosing types for the free classes gives precisely the joint
    ground typings in this profile. Installation retains written
    types and every eligible type shared by all those typings. -/
theorem typed_principal (headers : LegalHeaders work env ext)
    (h : Covered (specification work env ts) (declarations work)) :
    let s := specification work env ts
    let ds := declarations work
    ∃ checker z, prepare work env ext ts = .ok checker ∧ privateInputs ds checker.problem = .ok () z ∧
      (∀ ρ, WellTyped s ds ρ ↔ Instance checker.problem ds ρ) ∧ AnswersWith s ds (Common s ds) z := by
  obtain ⟨c,ok⟩ := (prepare_iff work env ext ts).mpr headers
  rw [←prepared_schema ok] at h ⊢
  have cat := (prepared ok).catalog
  have tag := prepared_tags ok
  obtain ⟨s,run,answers⟩ := (h.interprets cat tag).installed cat
  exact ⟨c,_,ok,run,fun _ => h.principal cat tag,answers⟩

end ViveProofs.Inference.Headers.Guarded
