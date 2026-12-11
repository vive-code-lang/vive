-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Inventory
import ViveProofs.Diagnostics.Editor.Navigation.Word
import ViveProofs.Diagnostics.Editor.Navigation.Projection
import ViveProofs.Diagnostics.Editor.Position.Row

/-! The exact source token and typed or lexical binding chosen for a cursor lookup. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Lean.Lsp (Range)
open Vive.Surface (Token)
open Position (Spelling)

def under (d : Document) (p : Pos) := (d.row (p.line+1)).find? fun t => contains (d.span (t,t)) p

theorem retained {key name : String} (i : Index) (names : SymbolLookup) (found : names key = some s) :
    i.memberScope doc names name start key = some s := by
  unfold Index.memberScope
  simp only [Id.run]
  repeat' first | assumption | split
  all_goals simp [found]

def Chosen (i : Index) (p : Pos) (t : Token) (name : String) (loc : Range) (sym : Symbol) (hit : Range) :=
  (i.uses[loc.start]? = some sym ∧ loc = hit) ∨
  (i.uses[loc.start]? = none ∧ ((i.methodSites[loc.start]? = some sym ∧ loc = hit) ∨
    (i.methodSites[loc.start]? = none ∧ Vive.Identifier.valid t.text ∧
    Member i (i.memberScope i.doc (i.tokenScope p t name ((i.scope p)[·]?)) name (i.doc.before loc.end).2) name sym ∧
    (⟨(i.doc.before loc.end).2,loc.end⟩ : Range) = hit)))

def Choice (i : Index) (p : Pos) (t : Token) (s : Symbol) (r : Range) :=
  let loc := i.doc.span (t,t)
  Chosen i p t (i.doc.before loc.end).1 loc s r

theorem resolve_iff (i : Index) (p : Pos) : i.resolve? p = some (s,r) ↔ ∃ t, under i.doc p = some t ∧ Choice i p t s r := by
  unfold Index.resolve? Index.resolveToken? under
  rw [visible_eq_scope]
  cases (i.doc.row (p.line+1)).find? (fun t => contains (i.doc.span (t,t)) p) with
  | none => simp
  | some t =>
    let place := i.doc.span (t,t)
    simp only [Option.some.injEq,exists_eq_left',Choice,Chosen,←member_iff]
    cases hit : i.uses[place.start]? <;> unfold place at hit
    · cases receiver : i.methodSites[place.start]? <;> unfold place at receiver
      · cases valid : Vive.Identifier.valid t.text <;>
          simp [hit,receiver,valid,guard,Option.bind_eq_some,←and_assoc,exists_and_right]
      · simp [hit,receiver]
    · simp [hit]

structure Selection (i : Index) (p : Pos) (sym : Symbol) (r : Range) where
  token : Token
  source : Spelling i.doc.map.source token
  picked : under i.doc p = some token
  line : token.line = p.line+1
  covered : contains source.area p
  origin : Chosen i p token (name source) source.area sym r

/-- The selected symbol belongs to the exact token under the
    user's cursor. Named lookup follows its maximal qualification
    in the original source after checking typed uses and receiver calls. -/
theorem selected {i : Index} {key : String} (parsed : i.doc = Document.parse key i.doc.map.source)
    (hit : i.resolve? p = some (sym,r)) : Nonempty (Selection i p sym r) := by
  obtain ⟨t,lookup_,choose⟩ := (resolve_iff i p).mp hit
  obtain ⟨inside,n,lt,eq,_⟩ := Array.find?_eq_some_iff_getElem.mp lookup_
  have mem : t ∈ (Document.parse key i.doc.map.source).row (p.line+1) := by
    rw [←parsed,←eq]
    exact Array.getElem_mem lt
  obtain ⟨⟨src⟩,line⟩ := (Position.parsed key i.doc.map.source (p.line+1) (by omega)).source t mem
  have area : i.doc.span (t,t) = src.area :=
    (congrArg (fun d : Document => d.span (t,t)) parsed).trans src.span
  have pre : (i.doc.before src.area.end).1 = name src :=
    (congrArg (fun d : Document => (d.before src.area.end).1) parsed).trans (at_token src)
  refine ⟨⟨t,src,lookup_,line,?_,?_⟩⟩
  · rwa [area] at inside
  · simpa only [Choice,area,pre] using choose

theorem selected_iff {i : Index} {key : String} (parsed : i.doc = Document.parse key i.doc.map.source) :
    i.resolve? p = some (sym,r) ↔ Nonempty (Selection i p sym r) := by
  refine ⟨selected parsed,?_⟩
  rintro ⟨src⟩
  apply (resolve_iff i p).mpr
  refine ⟨src.token,src.picked,?_⟩
  have area := (congrArg (fun d : Document => d.span (src.token,src.token)) parsed).trans src.source.span
  have pre := (congrArg (fun d : Document => (d.before src.source.area.end).1) parsed).trans (at_token src.source)
  simpa only [Choice,area,pre] using src.origin


end Navigation

end ViveProofs.Diagnostics.Editor
