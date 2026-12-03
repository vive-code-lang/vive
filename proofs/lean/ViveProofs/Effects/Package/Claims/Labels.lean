-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Origin
import ViveProofs.Effects.Link.Claims
import ViveProofs.Parser.Declarations.Document
import ViveProofs.Parser.Modules.Graph
import Vive.Surface.Package.LocalUnits

/-! In every acquired value or mixed file, callable declarations have
    simple names and the owning module has canonical physical keys. -/
namespace ViveProofs.Effects.Package
open Vive.Surface Vive.Surface.Package
open ViveProofs.Parser.Declarations (namesOf parseModule_document_iff start_plain)
open ViveProofs.Parser.Modules (readModuleParts_iff Context)
open Symbols (Simple)

def Labels (u : ParsedModule) := ∀ d ∈ u.declarations, ∀ n ∈ namesOf d, Simple n

theorem Manifest.Read.labels (run : Manifest.Read body file path text u) : Labels u := by
  intro d mem
  cases body
  · exact Effects.Link.value_labels (parseModule_document_iff.mp run) mem
  rcases run with ordinary | ⟨frame,mixed⟩
  · exact Effects.Link.value_labels (parseModule_document_iff.mp ordinary) mem
  have all_ {parts} (read : readModuleParts file text (some path) .implementation = .ok parts)
      (mem : d ∈ parts.values.declarations) : ∀ n ∈ namesOf d, Simple n := by
    cases readModuleParts_iff.mp read with
    | explicit_ => simp [ViveProofs.Parser.Modules.interfaceOf] at mem
    | paired _ tokens form =>
      obtain ⟨_,_,span,item,_⟩ := form.member (Context.ofMixed tokens) mem
      exact Effects.Link.item_names item (start_plain.span span)
  exact all_ mixed mem

theorem Labels.defined (labels : Labels u) (seen : d ∈ u.declarations) (body : LocalUnits.defines d) : Simple d.name.text := by
  apply labels d seen
  cases eq : d.value <;> simp [namesOf,Vive.Surface.Parser.entries,eq]
  simp [LocalUnits.defines,eq] at body

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem Manifest.Admitted.valid_names (h : Manifest.Admitted o r b) : Catalog.NamesValid b.catalog := by
  obtain ⟨mid,items,_,extra,_⟩ := h.directory
  apply extra.physical
  apply items.physical
  simp [Catalog.NamesValid,Catalog.Canonical,Catalog.PrivateFinalizers,Manifest.base]

theorem Closed.valid_names (h : Closed s m r) (valid : Catalog.NamesValid m) : Catalog.NamesValid r := by
  refine ⟨?_,?_⟩
  · rw [h.header]; exact valid.1
  intro n hidden
  rw [h.header] at hidden
  obtain ⟨g,hit,private_⟩ := valid.2 n hidden
  exact ⟨g,(h.member _ _).mpr (.member hit),private_⟩

theorem Manifest.Captured.valid_names (h : Manifest.Captured o pkg ordinary specs docs trace i)
    (mem : m ∈ i.modules) : Catalog.NamesValid m := by
  obtain ⟨b,book,materialized⟩ := h.public_source mem
  exact materialized.valid_names (h.catalog.admitted _ book).valid_names

namespace Claims

structure Lexical (pkg : String) (i : Inputs) : Prop where
  owners : ∀ file ∈ i.units, ∀ m, i.scope.module? file.module = .ok m →
    m ∈ i.modules ∧ m.package = pkg ∧ m.name = file.module ∧ Catalog.Canonical m
  labels : ∀ file ∈ i.units, ∀ u, file.parsed = some u → Labels u

end Claims

theorem Manifest.Captured.lexical (h : Manifest.Captured o pkg ordinary specs docs trace i) : Claims.Lexical pkg i := by
  constructor
  · intro file seen m lookup
    obtain ⟨_,_,_,_,_,_,owner,loc,name,found,_⟩ := h.file_owner seen
    cases Except.ok.inj (lookup.symm.trans found)
    exact ⟨loc,h.exported.2.2.2 _ (Array.mem_toList.mpr loc),name,(h.valid_names loc).1⟩
  · intro file seen u parsed
    obtain ⟨b,hit,e,ev,rfl⟩ := h.file_iff.mp seen
    obtain ⟨_,_,_,_,read⟩ := (h.catalog.admitted _ hit).read (.source ev parsed)
    exact read.labels

end ViveProofs.Effects.Package
