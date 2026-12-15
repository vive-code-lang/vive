-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Inventory
import ViveProofs.Diagnostics.Editor.Navigation.Word
import ViveProofs.Diagnostics.Editor.Navigation.Projection
import ViveProofs.Diagnostics.Editor.Position.Row

/-! The source token and binding chosen for a cursor lookup. -/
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

/-- Authored import paths retain priority over a catalog declaration or use. -/
theorem named_iff (i : Index) :
    i.namedSite? t key start = some (Binding.mk sym hit) ↔
    i.modulePaths[start]? = some (Binding.mk sym hit) ∨
      (i.modulePaths[start]? = none ∧ i.catalogSymbol? t key = some sym ∧
        (let pos := if sym.kind == .property then i.doc.start t else start
         if sym.declaredAt i.doc pos then sym.range else ⟨pos,i.doc.stop t⟩) = hit) := by
  unfold Index.namedSite?
  cases i.modulePaths[start]? <;> cases i.catalogSymbol? t key <;> simp
  rintro rfl
  rfl

theorem named_without_codes (i : Index) (empty : i.codes.isEmpty) :
    i.namedSite? t key start = i.modulePaths[start]? := by
  have h : i.catalogSymbol? t key = none := by
    simp only [Index.catalogSymbol?,empty,Bool.not_true]
    rfl
  simp [Index.namedSite?,h]

def Lexical (i : Index) (p : Pos) (t : Token) (loc : Range) (sym : Symbol) (hit : Range) :=
  let (name,start) := i.doc.nameAt t
  i.namedSite? t name start = some (Binding.mk sym hit) ∨
  (i.namedSite? t name start = none ∧ i.referenceToken t name ∧
    Member i (i.memberScope i.doc (i.tokenScope p t name ((i.scope p)[·]?)) name start) name sym ∧
    (⟨start,loc.end⟩ : Range) = hit)

def Chosen (i : Index) (p : Pos) (t : Token) (loc : Range) (sym : Symbol) (hit : Range) :=
  (i.methodSites[loc.start]? = some sym ∧ loc = hit) ∨
  (i.methodSites[loc.start]? = none ∧ Lexical i p t loc sym hit)

def Choice (i : Index) (p : Pos) (t : Token) (s : Symbol) (r : Range) :=
  Chosen i p t (i.doc.span (t,t)) s r

theorem resolve_iff (i : Index) (p : Pos) : i.resolve? p = some (s,r) ↔ ∃ t, under i.doc p = some t ∧ Choice i p t s r := by
  unfold Index.resolve? Index.resolveToken? under
  rw [visible_eq_scope]
  cases (i.doc.row (p.line+1)).find? (fun t => contains (i.doc.span (t,t)) p) with
  | none => simp
  | some t =>
    let place := i.doc.span (t,t)
    simp only [Option.some.injEq,exists_eq_left',Choice,Chosen,Lexical,←member_iff]
    cases receiver : i.methodSites[place.start]? <;> unfold place at receiver
    · cases site : i.namedSite? t (i.doc.nameAt t).1 (i.doc.nameAt t).2 with
      | some b => cases b; simp [receiver,site]
      | none =>
        cases valid : i.referenceToken t (i.doc.nameAt t).1 <;>
          simp [receiver,site,valid,guard,Option.bind_eq_some,←and_assoc,exists_and_right]
    · simp [receiver]

structure Selection (i : Index) (p : Pos) (sym : Symbol) (r : Range) where
  token : Token
  source : Spelling i.doc.map.source token
  picked : under i.doc p = some token
  line : token.line = p.line+1
  covered : contains source.area p
  origin : Chosen i p token source.area sym r

theorem Selection.qualified (src : Selection i p s r) (parsed : i.doc = Document.parse key i.doc.map.source) :
    Qualified i.doc.map.source (i.doc.row (p.line+1)) src.token (i.doc.nameAt src.token) := by
  obtain ⟨_,n,lt,eq,_⟩ := Array.find?_eq_some_iff_getElem.mp src.picked
  exact before_exact i.doc parsed (by omega) (eq ▸ Array.getElem_mem lt)

/-- The selected symbol belongs to the exact token under the
    user's cursor. Named lookup follows its maximal qualification
    in the original source after checking receiver calls, module paths and code selectors. -/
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
  refine ⟨⟨t,src,lookup_,line,?_,?_⟩⟩
  · rwa [area] at inside
  · simpa only [Choice,area] using choose

theorem selected_iff {i : Index} {key : String} (parsed : i.doc = Document.parse key i.doc.map.source) :
    i.resolve? p = some (sym,r) ↔ Nonempty (Selection i p sym r) := by
  refine ⟨selected parsed,?_⟩
  rintro ⟨src⟩
  apply (resolve_iff i p).mpr
  refine ⟨src.token,src.picked,?_⟩
  have area := (congrArg (fun d : Document => d.span (src.token,src.token)) parsed).trans src.source.span
  simpa only [Choice,area] using src.origin


end Navigation

end ViveProofs.Diagnostics.Editor
