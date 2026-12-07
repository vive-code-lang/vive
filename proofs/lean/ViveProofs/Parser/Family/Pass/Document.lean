-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Intervals
import ViveProofs.Parser.Family.Output.Position

/-! Preparing a file composes comment masking, template visibility
    and the complete declaration pass. Consumers can identify both
    the event covering a physical row and the event behind any
    selected row of its emitted text. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass
open Vive.Source.Comments (templateRows)
open CoreSyntax.Comments (Input Masked rows_iff hidden_rows)

structure Document (path text : String) (deps : DeclarationFamilies) (p : Prepared)
    (lines : Array String) (events : List Event) (last : State) (codes : Vive.Surface.Frame.Codes := {}) : Prop where
  input : Input text lines
  scope : Scope.Layers path text deps p.families
  hidden : p.hidden = (templateRows text).2
  walk : Walk path lines (Masked text) p.families {books := {codes}} events last
  eof : last.pos = lines.size
  expanded : p.expanded = last.expanded
  emitted : p.rows = last.output.rows
  collections : p.books = last.collections path

private theorem mask (text : String) : Collection.Mask (templateRows text).2 (Masked text) := fun _ => hidden_rows

private theorem prepare_eq : prepare path text deps codes = (do
    let fs ← Scope.prepare path text deps
    let t ← run path (templateRows text).1 (templateRows text).2 fs {books := {codes}}
    return ⟨fs,(templateRows text).2,t.expanded,t.output.rows,t.collections path⟩) := rfl

theorem Document.prepare (h : Document path text deps p lines es last codes) :
    Vive.Surface.Frame.FamilyPass.prepare path text deps codes = .ok p := by
  rw [prepare_eq,Scope.layers_iff.mpr h.scope]
  simp only [bind,Except.bind]
  rw [rows_iff.mpr h.input,(run_iff (mask text) (Nat.zero_le lines.size)).mpr ⟨es,h.walk,h.eof⟩]
  simp only [pure,Except.pure,←h.hidden,←h.expanded,←h.emitted,←h.collections]

def Record (path text : String) (deps : DeclarationFamilies) (p : Prepared) (codes : Vive.Surface.Frame.Codes := {}) :=
  ∃ lines es last, Document path text deps p lines es last codes

theorem prepare_iff : prepare path text deps codes = .ok p ↔ Record path text deps p codes := by
  constructor
  · intro h
    rw [prepare_eq] at h
    obtain ⟨fs,scope,rest⟩ := bind_ok h
    obtain ⟨last,out,done⟩ := bind_ok rest
    obtain ⟨es,walk,eof⟩ := (run_iff (mask text) (Nat.zero_le _)).mp out
    cases done
    exact ⟨_,es,last,rows_iff.mp rfl,Scope.layers_iff.mp scope,rfl,walk,eof,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,doc⟩
    exact doc.prepare

theorem Document.rows (h : Document path text deps p lines es last codes) :
    p.rows.toList = es.flatMap Event.rows := by rw [h.emitted,h.walk.written]; rfl

theorem Document.changed (h : Document path text deps p lines es last codes) :
    p.expanded ↔ ∃ e ∈ es, e.cause.changed := by
  rw [h.expanded,h.walk.expanded]
  simp [List.any_eq_true]

theorem Document.origin_iff {k : Nat} (h : Document path text deps p lines es last codes) :
    p.rows[k]? = some r ↔ Output.Position Event.rows es k r := by
  rw [←Output.position_iff,←h.rows,Array.getElem?_toList]

theorem Document.event (h : Document path text deps p lines es last codes) (mem : e ∈ es) :
    ∃ s t, s.pos < lines.size ∧ Step path lines (Masked text) p.families s e t := by
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  obtain ⟨s,t,_,live,step,_⟩ := h.walk.cut eq
  exact ⟨s,t,live,step⟩

theorem Document.covers (h : Document path text deps p lines es last codes) (live : i < (text.splitOn "\n").length) :
    ∃ e ∈ es, Covers e i ∧ ∀ other ∈ es, Covers other i → other = e := by
  have n : lines.size = (text.splitOn "\n").length := by simpa using congrArg List.length h.input.widths
  rw [←n,←h.eof] at live
  obtain ⟨e,mem,span⟩ := h.walk.covers_iff.mpr ⟨Nat.zero_le _,live⟩
  exact ⟨e,mem,span,fun _ same k => h.walk.ordered.unique same mem k span⟩

theorem Document.elected {files : Vive.Source.Files}
    (h : Document path text (files.importedFamilies inventory path) p lines es last codes)
    (loaded : files.availableFamilies = .ok inventory) :
    p.families[name]? = some d ↔ Scope.Resolved files path text name d :=
  Scope.resolved_iff loaded (Scope.layers_iff.mpr h.scope)

end Pass

end ViveProofs.Parser.Family
