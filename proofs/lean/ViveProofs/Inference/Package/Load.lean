-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Payload
import ViveProofs.Signatures.Coherence
import ViveProofs.Signatures.DecodeRequired
import ViveProofs.Parser.Declarations.Document

/-! Each numeric scheme recovered from a logical package interface
    has the declared origin, an ordinary parser derivation from the
    supplied text and the checked signature at its rigid nominal. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Lean (Json)
open Vive.Surface.Package (SourceScheme Interface)
open Authoring (Document)

structure Required (m : Interface) (row : Json) (d : Decl) (payload : SourceScheme) : Prop where
  name : row.getObjValAs? String "name" = .ok d.name.text
  origin : row.getObjValAs? String "origin" = .ok m.origin
  owner : payload.unit.name.text = m.name
  header : Header payload.unit d
  source : ∃ text, row.getObjValAs? String "source" = .ok text ∧
    Parser.Declarations.Document m.path text .source payload.unit ∧
    Payload m.path (Document.ofString text) payload.unit d payload

theorem required {m : Interface} (defn : Signatures.Definition m.path m.name m.origin row d payload) : Required m row d payload := by
  obtain ⟨text,field,parsed⟩ := defn.parsed
  exact ⟨defn.name,defn.origin,defn.owner,(header_iff ..).mp defn.header,text,field,
    Parser.Declarations.parseModule_document_iff.mp parsed,(payload_iff ..).mp (defn.text text field)⟩

/-- Every requested field entry in the archived API was present and
    checked, even when no consumer requests a closed instance. -/
theorem archive_entry (ok : Interface.fromApi api = .ok m)
    (field : api.getObjVal? "sourceSchemes" = .ok (.arr rows)) (mem : row ∈ rows) :
    ∃ d payload, m.schemes[d.name.text]? = some payload ∧ Required m row d payload := by
  obtain ⟨_,eq,all⟩ := Signatures.required_definitions ok field
  cases eq
  obtain ⟨d,payload,defn,entry⟩ := all row mem
  exact ⟨d,payload,entry,required defn⟩

/-- For every named scheme returned by loading, its source payload
    has been parsed and checked with the defining package identity. -/
theorem archive_scheme (ok : Interface.fromApi api = .ok m) {k : String}
    (lookup : m.schemes[k]? = some payload) :
    k ∉ m.members ∧ ∃ row d, d.name.text = k ∧ Required m row d payload := by
  obtain ⟨sep,row,d,name,defn⟩ := (Signatures.coherent ok).schemes _ _ lookup
  exact ⟨sep,row,d,name,required defn⟩

theorem Required.authored (h : Required m row d payload) {text : String}
    (field : row.getObjValAs? String "source" = .ok text) : Authored text payload.unit d payload.source := by
  obtain ⟨_,old,_,src⟩ := h.source
  cases Except.ok.inj (old.symm.trans field)
  exact (source_iff (Text.Document.indexed _) ..).mp src.2.1

theorem Required.typed (h : Required m row d payload) :
    ∃ fn b w f, let t := Templates.plan {} m.path d fn b
      Contract d fn b ∧ SelfContained m.path d fn b ∧ Opened m.path payload.unit t w t.rigid ∧
      Solved w t.rigid f payload.requirements ∧ f.decl = w.decl ∧ Templates.PublishedTypes t t.rigid f := by
  obtain ⟨_,_,_,src⟩ := h.source
  exact src.typed

end ViveProofs.Inference.Package
