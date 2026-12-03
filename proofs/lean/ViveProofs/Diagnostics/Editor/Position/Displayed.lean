-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Report
import ViveProofs.Diagnostics.Editor.Position.Row

/-! The rendered diagnostic identifies its authored source range in every document, including one with lexical errors. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Lean.Lsp (Range)
open Vive.Surface (Token)
open Vive.Surface.Frame.LocatedMessage (render)

/-- The diagnostic highlights one complete source token, or the
    zero-width reported point when all tokens precede it. -/
inductive Region (path text : String) (p : Problem) : Range → Prop
  | token (s : Spelling text t) (at_ : t.line = p.line) (end_ : p.column < t.column + t.text.length) :
      Region path text p s.area
  | point (past : ∀ t ∈ (Document.parse path text).row p.line, t.column + t.text.length ≤ p.column) :
      Region path text p ⟨(Document.parse path text).pos p.line p.column,(Document.parse path text).pos p.line p.column⟩

theorem region {p : Problem} (positive : 0 < p.line) (chosen : Selection (Document.parse path text) p r) :
    Region path text p r := by
  cases chosen with
  | point past => exact .point past
  | token i bound after_ _ =>
    obtain ⟨⟨s⟩,eq⟩ := (parsed path text p.line positive).source _ (Array.getElem_mem bound)
    rw [s.span]
    exact .token s eq after_

theorem range_of {p : Problem} (positive : 0 < p.line) :
    let d := Document.parse path text
    ∃ r, Payload d p r (p.report d) ∧ Region path text p r := by
  intro d
  obtain ⟨r,fields⟩ := payload d p
  exact ⟨r,fields,region positive fields.selected⟩

/-- This holds with any lexer outcome, including the fallback that
    recognizes intact lines around an unfinished literal. -/
theorem inside {t : Token} (p : Problem) (positive : 0 < p.line) (hit : t ∈ (Document.parse path text).row p.line)
    (covered : covers t p.column) : ∃ src : Spelling text t,
      Payload (Document.parse path text) p src.area (p.report (Document.parse path text)) := by
  have row := parsed path text _ positive
  obtain ⟨⟨s⟩,_⟩ := row.source _ hit
  obtain ⟨r,fields⟩ := payload (Document.parse path text) p
  rw [selected fields.selected (row.covering hit covered),s.span] at fields
  exact ⟨s,fields⟩

theorem displayed {idx : Index} {srv : Server}
    (known : file ∈ paths idx srv) (longest : Maximal (paths idx srv) (render (some file) n addr why) file)
    (active : srv.docs[idx.pathFor (Problem.atAddress file n addr why)]? = some doc_)
    (read : doc_.index.doc = Document.parse path text) (positive : 0 < n) :
    ∃ json r, Published idx srv (Problem.atAddress file n addr why) (render (some file) n addr why) doc_ json ∧
      Payload doc_.index.doc (Problem.atAddress file n addr why) r json ∧ Region path text (Problem.atAddress file n addr why) r := by
  obtain ⟨json,done⟩ := display known longest active
  obtain ⟨r,fields⟩ := done.decoded
  refine ⟨json,r,done,fields,?_⟩
  have line := (address file why n addr).2.1
  exact region (by rwa [line]) (read ▸ fields.selected)

end Position

end ViveProofs.Diagnostics.Editor
