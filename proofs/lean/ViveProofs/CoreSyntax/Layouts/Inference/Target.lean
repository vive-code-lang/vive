-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Signature

/-! Procedure lookup for physical type inference. A name in the
    caller's file takes priority. Cross-file lookup needs an export.
    Every selected site has a declaration, including after shadowing. -/
namespace ViveProofs.CoreSyntax.Layouts.Index
open Vive.Frontend.Layouts
open Vive.Source (Module Procedure Declaration)

def Defines (ms : List Module) (key : Site) (p : Procedure) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, d.procedure = some p ∧ key = (m.file.getD "",stem p.name)

def Exports (ms : List Module) (name : String) (key : Site) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, ∃ p, d.procedure = some p ∧ !d.isPrivate ∧
    stem p.name = name ∧ key = (m.file.getD "",name)

theorem definition_iff : (key,p) ∈ bindings ms definition ↔ Defines ms key p := by
  have one (file) (d) : (key,p) ∈ definition file d ↔ d.procedure = some p ∧ key = (file,stem p.name) := by
    cases h : d.procedure <;> simp [definition,h,siteOf_eq]
    constructor
    · rintro ⟨hit,rfl⟩; exact ⟨rfl,hit⟩
    · rintro ⟨rfl,hit⟩; exact ⟨hit,rfl⟩
  simp only [contributed,one,Defines]

theorem public_iff : (name,key) ∈ bindings ms public_ ↔ Exports ms name key := by
  have one (file) (d) : (name,key) ∈ public_ file d ↔ ∃ p, d.procedure = some p ∧ !d.isPrivate ∧
      stem p.name = name ∧ key = (file,name) := by
    cases h : d.procedure <;> cases visible : d.isPrivate <;> simp [public_,definition,visible,h,siteOf_eq]
    constructor <;> rintro ⟨rfl,eq⟩ <;> exact ⟨rfl,eq⟩
  simp only [contributed,one,Exports]

theorem contains_iff : (catalog ms).declarations.contains key ↔ ∃ p, Defines ms key p := by
  rw [Std.HashMap.contains_eq_isSome_getElem?,declarations,latest,List.lookup_isSome_iff]
  simp only [Prod.exists,List.mem_reverse,beq_iff_eq]
  cases key; simp [definition_iff]

theorem exports_defined (e : Exports ms name key) : ∃ p, Defines ms key p := by
  obtain ⟨m,mm,d,dd,p,sig,_,rfl,eq⟩ := e
  exact ⟨p,m,mm,d,dd,sig,eq⟩

def Visible (ms : List Module) (path raw : String) (site : Site) :=
  let localSite := (path,stem raw)
  (site = localSite ∧ ∃ p, Defines ms localSite p) ∨
    (¬∃ p, Defines ms localSite p) ∧ Last (bindings ms public_) (stem raw) site

theorem target_iff : (catalog ms).target? path raw = some site ↔ Visible ms path raw site := by
  simp only [Catalog.target?,siteOf_eq,Visible,←contains_iff,publicNames,←latest_iff]
  split <;> simp_all
  exact eq_comm

theorem Visible.declared (call : Visible ms path raw site) :
    (∃ p, Defines ms site p) ∧ (site = (path,stem raw) ∨ Exports ms (stem raw) site) := by
  rcases call with ⟨rfl,found⟩ | ⟨_,last⟩
  · exact ⟨found,.inl rfl⟩
  · have e := public_iff.mp (latest_mem (latest_iff.mpr last))
    exact ⟨exports_defined e,.inr e⟩

def Selected (ms : List Module) (path raw : String) (site : Site) (p : Procedure) :=
  Visible ms path raw site ∧ Last (bindings ms definition) site p

theorem selects (call : (catalog ms).target? path raw = some site) :
    Selected ms path raw site (catalog ms).declarations[site]! := by
  have visible := target_iff.mp call
  have present := contains_iff.mpr visible.declared.1
  rw [Std.HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists] at present
  obtain ⟨p,yes⟩ := present
  refine ⟨visible,latest_iff.mp ?_⟩
  rw [←declarations,Std.HashMap.getElem!_eq_get!_getElem?,yes]
  rfl

theorem selected_iff : Selected ms path raw site p ↔
    (catalog ms).target? path raw = some site ∧ (catalog ms).declarations[site]! = p := by
  constructor
  · rintro ⟨visible,last⟩
    have call := target_iff.mpr visible
    exact ⟨call,Option.some.inj ((latest_iff.mpr (selects call).2).symm.trans (latest_iff.mpr last))⟩
  · rintro ⟨call,rfl⟩
    exact selects call

theorem Selected.origin (s : Selected ms path raw site p) :
    Defines ms site p ∧ (site = (path,stem raw) ∨ Exports ms (stem raw) site) :=
  ⟨definition_iff.mp (latest_mem (latest_iff.mpr s.2)),s.1.declared.2⟩

end ViveProofs.CoreSyntax.Layouts.Index

