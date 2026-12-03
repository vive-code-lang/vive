-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Registry
import ViveProofs.Effects.Package.Claims.Labels

/-! The published closure contains every referenced local type and
    each public type of a selected supplier. Absence is preserved. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Inference.Package.Nominal (Needs Snapshot replica needs_public)
open Catalog (TypeKeys)
open Std (HashMap)

structure Slot (dst : Interface) (k : String) (d : Decl) (g : Decl) : Prop where
  read : dst.types[k]? = some g
  name : g.name.text = d.name.text
  public : g.isPublic = d.isPublic

theorem Supplier.needed (r : Supplier s m out) (keys : TypeKeys m) (active : Needs m k) (hit : m.types[k]? = some d) :
    ∃ g, Slot out k d g := by
  cases r with
  | same => exact ⟨d,hit,rfl,rfl⟩
  | archive copy => exact ⟨replica k d,(copy.declarations _ _).mpr ⟨d,hit,active,rfl⟩,(keys _ _ hit).symm,rfl⟩

theorem Supplier.published (r : Supplier s m out) (keys : TypeKeys m) (hit : m.types[k]? = some d) (pub : d.isPublic) :
    ∃ g, Slot out k d g := r.needed keys (needs_public hit pub) hit

theorem Supplier.missing (r : Supplier s m out) {k : String} (miss : k ∉ m.types) : k ∉ out.types := by
  cases r with
  | same => exact miss
  | archive copy =>
    intro got
    obtain ⟨_,hit,_⟩ := (copy.declarations _ _).mp (HashMap.getElem?_eq_some_getElem (h' := got))
    rw [HashMap.getElem?_eq_none miss] at hit
    cases hit

theorem Supplier.standard (r : Supplier s m out) (ok : Standard m k) : Standard out k := by
  rcases ok with eq | ⟨label,none_⟩
  · exact .inl eq
  · exact .inr ⟨label,r.missing none_⟩

theorem Slot.builtin {m : Interface} (r : Slot dst k d g) (hit : m.types[k]? = some d) : dst.builtin k = m.builtin k := by
  simp [Interface.builtin,HashMap.contains_eq_isSome_getElem?,r.read,hit]

theorem no_local (path : qualified raw = some parts) : ¬Standard m raw := by
  intro st
  have one : raw.splitOn "." = [raw] := (Text.splitOn_one _ '.').mpr ⟨rfl,st.plain⟩
  simp [qualified,one] at path

theorem Ready.intrinsic (h : Ready s t m recv) (supplied : Needs m raw) (before : Intrinsic s m raw owner name) :
    ∃ u, Intrinsic t recv raw u name := by
  cases before with
  | local_ yes => exact ⟨recv,.local_ ((Supplier.archive h.capture).standard yes)⟩
  | located _ slash parts lookup std =>
    have exact_ := h.producer.origin _ _ lookup
    have slot := (binding_iff h.producer).mpr (.exact (m := m) lookup)
    obtain ⟨_,u,got,alias_⟩ := h.providers _ _ ⟨raw,name,supplied,parts⟩ slot
    rw [←exact_] at got
    exact ⟨u,.located (no_local parts) slash parts got (alias_.standard std)⟩

def Flat (m : Interface) := ∀ k ∈ m.types, qualified k = none

theorem flat {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {trace : Manifest.Trace M}
    (cap : Manifest.Captured o pkg ordinary specs docs trace i) (mem : m ∈ i.modules) : Flat m := by
  obtain ⟨b,source,_,all_⟩ := Inference.Package.Nominal.sources cap mem
  intro k hit
  obtain ⟨name,nom,mode,u,unit,item⟩ := (all_ _ _).mp (HashMap.getElem?_eq_some_getElem (h' := hit))
  obtain ⟨_,_,_,_,parsed⟩ := (cap.catalog.admitted b source).read unit
  apply Inference.Package.Workers.unqualified
  rw [←name]
  apply parsed.labels _ item
  cases val : m.types[k].value <;> simp [ViveProofs.Parser.Declarations.namesOf,Vive.Surface.Parser.entries,val]
  all_goals simp [Catalog.nominal,val] at nom

end ViveProofs.Effects.Package.Consumer
