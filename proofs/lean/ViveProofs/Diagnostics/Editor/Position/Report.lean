-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Picks
import ViveProofs.Diagnostics.Editor.Report

/-! A reported diagnostic points to the complete UTF-16 span of its original token in the open document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token lex)
open Vive.Surface.Frame.LocatedMessage (render)

theorem selected (spot : Selection d p r) (at_ : p.column = some col)
    (hit : (d.row p.line).find? (reportAt col) = some t) : r = d.span (t,t) := by
  cases spot with
  | row missing => cases missing.symm.trans at_
  | point c known past =>
    rw [←Option.some.inj (known.symm.trans at_)] at hit
    have none_ : (d.row p.line).find? (reportAt c) = none := Array.find?_eq_none.mpr (by simpa [reportAt] using past)
    rw [none_] at hit
    contradiction
  | token c known i bound ok prev =>
    rw [←Option.some.inj (known.symm.trans at_)] at hit
    have get : (d.row p.line).find? (reportAt c) = some (d.row p.line)[i] :=
      Array.find?_eq_some_iff_getElem.mpr ⟨by simpa [reportAt] using ok,i,bound,rfl,by simpa [reportAt] using prev⟩
    rw [Option.some.inj (get.symm.trans hit)]

theorem token {p : Problem} (read : lex path text 1 = .ok ts) (hit : t ∈ ts) (real : t.text ≠ "<eof>")
    (line : p.line = t.line) (at_ : p.column = some col) (inside : covers t col) (src : Spelling text t)
    (links : List Lean.Json := []) :
    let doc := Document.parse path text
    Payload doc p src.area (p.report doc links) := by
  intro d
  obtain ⟨range,fields⟩ := payload d p links
  have choose := covering read hit real inside
  rw [←line] at choose
  rw [selected fields.selected at_ choose,src.span] at fields
  exact fields

/-- A diagnostic at any scalar in a real source token names its
    original document and exposes that token's exact UTF-16 range
    in the JSON payload. -/
theorem reported {t : Token} {idx : Index} {srv : Server} (known : file ∈ paths idx srv)
    (longest : Maximal (paths idx srv) (render (some file) t.line (.token col) why) file)
    (opened : srv.docs[idx.pathFor (Problem.atAddress file t.line (.token col) why)]? = some doc_)
    (parsed : doc_.index.doc = Document.parse path text)
    (read : lex path text 1 = .ok ts) (hit : t ∈ ts) (real : t.text ≠ "<eof>") (inside : covers t col) :
    ∃ src : Spelling text t, ∃ json, Vive.Editor.report idx srv (render (some file) t.line (.token col) why) =
      pure (doc_.uri,json) ∧ Payload doc_.index.doc (Problem.atAddress file t.line (.token col) why) src.area json := by
  obtain ⟨src⟩ := emitted read hit real
  have r := report_hit (recognized_render known longest) opened
  refine ⟨src,_,r,?_⟩
  rw [parsed]
  have loc := address file why t.line (.token col)
  exact token read hit real loc.2.1 loc.2.2.1 inside src _


end Position

end ViveProofs.Diagnostics.Editor
