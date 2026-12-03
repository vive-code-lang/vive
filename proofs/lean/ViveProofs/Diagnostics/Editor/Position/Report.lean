-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Picks
import ViveProofs.Diagnostics.Editor.Report

/-! A reported diagnostic points to the complete UTF-16 span of its original token in the open document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token lexFrame)
open Vive.Surface.Frame.LocatedMessage (render)

theorem selected (spot : Selection d p r) (hit : (d.row p.line).find? (reportAt p.column) = some t) :
    r = d.span (t,t) := by
  cases spot with
  | point past =>
    have none_ : (d.row p.line).find? (reportAt p.column) = none := Array.find?_eq_none.mpr (by simpa [reportAt] using past)
    rw [none_] at hit
    contradiction
  | token i bound ok prev =>
    have get : (d.row p.line).find? (reportAt p.column) = some (d.row p.line)[i] :=
      Array.find?_eq_some_iff_getElem.mpr ⟨by simpa [reportAt] using ok,i,bound,rfl,by simpa [reportAt] using prev⟩
    rw [Option.some.inj (get.symm.trans hit)]

theorem token {p : Problem} (read : lexFrame path text 1 = .ok ts) (hit : t ∈ ts) (real : t.text ≠ "<eof>")
    (line : p.line = t.line) (inside : covers t p.column) (src : Spelling text t) :
    let doc := Document.parse path text
    Payload doc p src.area (p.report doc) := by
  intro d
  obtain ⟨range,fields⟩ := payload d p
  have choose := covering read hit real inside
  rw [←line] at choose
  rw [selected fields.selected choose,src.span] at fields
  exact fields

/-- A diagnostic at any scalar in a real source token names its
    original document and exposes that token's exact UTF-16 range
    in the JSON payload. -/
theorem reported {t : Token} {idx : Index} {srv : Server} (known : file ∈ paths idx srv)
    (longest : Maximal (paths idx srv) (render (some file) t.line (.token col) why) file)
    (opened : srv.docs[idx.pathFor (Problem.atAddress file t.line (.token col) why)]? = some doc_)
    (parsed : doc_.index.doc = Document.parse path text)
    (read : lexFrame path text 1 = .ok ts) (hit : t ∈ ts) (real : t.text ≠ "<eof>") (inside : covers t col) :
    ∃ src : Spelling text t, ∃ json, Vive.Editor.report idx srv (render (some file) t.line (.token col) why) =
      pure (doc_.uri,json) ∧ Payload doc_.index.doc (Problem.atAddress file t.line (.token col) why) src.area json := by
  obtain ⟨src⟩ := emitted read hit real
  have r := report_hit (recognized_render known longest) opened
  refine ⟨src,_,r,?_⟩
  rw [parsed]
  have loc := address file why t.line (.token col)
  exact token read hit real loc.2.1 (by rwa [loc.2.2.1]) src


end Position

end ViveProofs.Diagnostics.Editor
