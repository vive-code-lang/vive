-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Records.Catalog
import ViveProofs.Cost.NativeLayout.Objects
import ViveProofs.Cost.Cache.Archive
import ViveProofs.Packages.Declarations.Producer

/-! A package checks its own records together with the declarations
    in its dependency headers. A linked catalog can use the results
    from multiple such contexts when it preserves their declarations. -/
namespace ViveProofs.Packages.NativeLayout
open Vive.Core
open Cost.NativeLayout (Profile Separate)
open Cost.Cache (Request)
open Cost.Inline (SameSchema Includes)
open Vive.Compiler.Package (preparedSource bindDisposers admit)

def Declared (rs : List Record) :=
  ∃ p locals mode, Check.checkDeclarations p locals mode = .ok rs ∧ Separate p.records

theorem Declared.profile (h : Declared rs) : Profile rs :=
  let ⟨_,_,_,done,separate⟩ := h
  Profile.declared done separate

theorem Declared.closed (h : Declared rs) : Records.Catalog.Closed rs :=
  let ⟨_,_,_,done,_⟩ := h
  Records.Catalog.declared done

theorem Declared.supplies (h : Declared rs) (embed : Cost.Inline.Embeds rs target) :
    Cost.Inline.Supplies rs target :=
  let ⟨_,_,_,done,_⟩ := h
  Cost.Inline.declarations_in done embed

/-- Each retained schema has a checked context whose declarations
    agree on all type inputs in the link. Independent suppliers may
    provide different contexts. -/
def Covered (rs : List Record) := ∀ r ∈ rs, ∃ src d, Declared src ∧ d ∈ src ∧ SameSchema d r ∧ Includes src rs

theorem Covered.profile (sources : Covered rs) (unique : (rs.map Record.name).Nodup) : Profile rs := by
  have growth : Records.Catalog.Covered rs := by
    intro r mem
    obtain ⟨ctx,d,ok,inside,same,sub⟩ := sources r mem
    exact ⟨ctx,ok.closed,ok.profile.growth,.of_includes unique sub,List.mem_map.mpr ⟨d,inside,same.name⟩⟩
  have layouts : Cost.Inline.Supplies rs rs := by
    intro r mem
    obtain ⟨_,_,ok,inside,same,sub⟩ := sources r mem
    rw [←same.name]
    exact ok.supplies (.of_includes unique sub) _ inside
  refine ⟨growth.admitted unique,layouts.layouts,?_,?_⟩
  · intro r m
    obtain ⟨_,d,ok,hit,same,sub⟩ := sources r m
    unfold Cost.NativeLayout.Methods
    rw [←same.vtable]
    exact (ok.profile.slots d hit).embedded ok.profile.layouts (.of_includes unique sub)
  intro r m
  obtain ⟨_,d,ok,hit,same,_⟩ := sources r m
  rw [←same.vtable,←same.reprC]
  exact ok.profile.products d hit

private theorem lexical (src : Vive.Frontend.packageDeclarations modules hs = .ok (d,headers)) :
    Separate (preparedSource d.program dep symbols origins edits).records := by
  unfold preparedSource
  rw [(Publication.declarations (bindDisposers d.program dep.records) symbols origins edits).1]
  obtain ⟨rebind,eq,same⟩ := Publication.bound_disposers d.program dep.records
  rw [eq]
  intro x hit flag
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
  have repr_ := congrArg Record.reprC (same y).1
  have table := congrArg Record.vtable (same y).1
  exact table.trans (Separate.package src y mem (repr_ ▸ flag))

theorem prepared (done : Request.prepare input = .ok job) : Declared job.bound.records := by
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨⟨_,_⟩,parsed,done⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨b,loaded,done⟩ := Result.bind_ok done
  cases done
  obtain ⟨same,_,read⟩ := Admission.bound_records loaded
  exact ⟨_,_,_,read,same.symm ▸ lexical parsed⟩

/-- The declared context includes the retained local archive and
    the source-visible record types of its dependencies. -/
def Publisher (u : Vive.Compiler.Package.Unit) (rs : List Record) := Declared rs ∧ u.records ⊆ rs

theorem publisher (ran : admit identity modules deps prev origins hidden refine_ edits symbols = .ok product) :
    ∃ rs, Publisher product.image rs := by
  obtain ⟨_,_,_,_,s,_,_,parsed,_,_,done,_,h⟩ := Publication.admitted_image ran
  obtain ⟨unit,_,_,made,eq⟩ := Admission.prepared_output done
  obtain ⟨_,_,same,_,check_⟩ := Admission.prepared_records made
  cases eq
  exact ⟨unit.checked.records,⟨_,_,_,check_,same.symm ▸ lexical parsed⟩,
    fun _ m => (Declarations.selected_record h).mp m |>.1⟩

end ViveProofs.Packages.NativeLayout
