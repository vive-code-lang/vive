-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Client
import ViveProofs.Diagnostics.Editor.Position.Identifier
import ViveProofs.Inference.Origins.Tokens.Exact

/-! A checked variable occurrence and its declaration are the original lexer tokens, with an exact UTF-16 destination. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (Token Site validName)
open Inference.Origins.Tokens (Lexed Exact)
open Position (Spelling)

theorem InDocument.exact_ (src : InDocument text worker k tok) : Exact text k tok := by
  obtain ⟨_,_,_,source,_,mem,_,edge⟩ := src
  exact Inference.Origins.Tokens.exact_tokens source mem edge

/-- Both words belong to the full lexer stream of the source profile
    that produced this declaration. Their spellings agree. -/
structure Endpoints (d : Document) (use binder : Token) where
  mode : Bool
  occurrence : Lexed mode d.map.source use
  declaration : Lexed mode d.map.source binder
  same : use.text = binder.text
  valid : validName binder.text
  region : Spelling d.map.source binder

def Endpoints.location (h : Endpoints d use binder) : Lean.Lsp.Location := ⟨d.uri,h.region.area⟩

theorem Endpoints.range (h : Endpoints d use binder) (doc : d = Document.parse key d.map.source) :
    d.atToken binder = h.location := by
  have eq := (congrArg (fun s : Document => s.span (binder,binder)) doc).trans h.region.span
  unfold Document.atToken Endpoints.location
  rw [eq]

private theorem coordinates (key : token_.toSite.key = (line,col)) (located : line ≠ 0) :
    (token_ : Token).line = line ∧ token_.column = col := by
  unfold Site.key at key
  split at key
  · exact Prod.mk.inj key
  · exact (located (Prod.mk.inj key).1.symm).elim

theorem scanned_token (doc : d = Document.parse path d.map.source) (hit : under d pos = some t) :
    Nonempty (Position.Scanned d.map.source t) := by
  have mem : t ∈ (Document.parse path d.map.source).row (pos.line+1) := by
    rw [←doc]
    exact Array.mem_of_find?_eq_some hit
  exact ((Position.parsed path d.map.source (pos.line+1) (by omega)).picked t mem).1

theorem Bound.endpoints (b : Bound d fn pos sym) (hit : under d p = some use) (start : d.start use = pos)
    (token_ : Exact d.map.source (b.line,b.column) b.token) (doc : d = Document.parse k d.map.source) :
    use.toSite.key = (b.line,b.column) ∧ Nonempty (Endpoints d use b.token) := by
  obtain ⟨mode,first,syntax_,decl,key,name,valid⟩ := token_
  obtain ⟨current⟩ := Position.scanned syntax_
  obtain ⟨dest⟩ := Position.spelling decl
  obtain ⟨selected⟩ := scanned_token doc hit
  obtain ⟨line,col⟩ := coordinates key b.located
  have from_ := (congrArg (fun d : Document => d.start first) doc).trans current.toSpelling.start
  have to_ := (congrArg (fun d : Document => d.start use) doc).trans selected.toSpelling.start
  have loc : current.toSpelling.area.start = selected.toSpelling.area.start := by
    rw [←from_,←to_,start,Document.start,line,col,b.site]
  have equal := current.identifier selected loc (name.symm ▸ valid)
  subst first
  exact ⟨key,⟨⟨mode,syntax_,decl,name,valid,dest⟩⟩⟩

end Navigation

end ViveProofs.Diagnostics.Editor
