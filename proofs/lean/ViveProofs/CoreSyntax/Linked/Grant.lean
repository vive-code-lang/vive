-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Linked.Provider

/-! A grant has an actual source file, a complete frame interval,
    a typed header word at the claimed ordinal and an expose clause
    inside the same interval. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core.IR (FieldIdentity)
open Vive.Source (Files Declaration Line)
open Vive.Source.Rows (Row Cursor)
open ViveProofs.Diagnostics.Captured (Textual)
open Schemas (Heading Exposes)
open Schemas.Groups (Exposed)

structure Grant (files : Files) (id_ : FieldIdentity) (name : String) where
  text : String
  original : (id_.owner,text) ∈ files.texts
  rows : List Row
  stop : Cursor
  document : File.Document text rows stop
  declaration : Declaration
  site : File.FrameSite (some id_.owner) rows declaration
  fields : List String
  header : Heading id_.frame fields declaration.header.words
  member : fields[id_.index]? = some (name ++ ":word")
  clause : Line
  within : clause ∈ declaration.body.toList
  exposes : Exposes name clause.words

theorem Grant.positions (g : Grant files id_ name) :
    File.At g.text (some id_.owner) g.rows g.declaration.header ∧
    File.At g.text (some id_.owner) g.rows g.clause ∧ g.declaration.header.number < g.clause.number ∧
      ∃ last : Row, g.rows[last.number-1]? = some last ∧ (g.rows[last.number]?.all fun x => Vive.Source.Rows.topLevel x.slice) ∧ g.clause.number ≤ last.number := by
  obtain ⟨header,last,member,end_,body⟩ := g.site.positions g.document
  obtain ⟨source,begin_,stop⟩ := body _ g.within
  obtain ⟨r,index,auth,hd⟩ := header
  have kind : g.declaration.words.head? = some "frame" := by
    rcases g.header with head | head <;> simp [Declaration.words,head]
  have normalized : g.declaration.header.words = Vive.Source.visibleHeader (File.written r) := congrArg Line.words hd
  have same := Header.stable_words normalized kind (by decide)
  refine ⟨⟨r,index,auth,?_⟩,source,begin_,last,member,end_,stop⟩
  rw [hd,File.headerAt,←normalized,same]
  rfl

private theorem marked_word (h : Schemas.Spells w f) (tag : f.type = some "word") : w = f.name ++ ":word" := by
  rcases h.2 with ⟨_,k⟩ | ⟨ty,rfl,_,k⟩
  · rw [tag] at k; cases k
  · rw [tag] at k
    unfold Schemas.declared at k
    split at k <;> cases k
    apply String.ext; simp

theorem grant (whole : Textual.all files) (read : Surface.OrderedModules files ms) (h : Exposed ms id_ name) :
    Nonempty (Grant files id_ name) := by
  obtain ⟨f,src,brand,owner,field,index,spelled,seen,kind⟩ := h
  obtain ⟨text,has,rows,stop,d,doc,region,spec⟩ := Schemas.Linked.provider whole read src
  obtain ⟨line,member,grant_⟩ := spec.exposes.mp seen
  obtain ⟨fields,shape,shared,body⟩ := spec
  have titles := Schemas.heading shape shared
  obtain ⟨w,hit,word⟩ := body.header.2.2.index index
  rw [marked_word word kind,spelled] at hit
  exact ⟨⟨text,owner.symm ▸ has,rows,stop,doc,d,owner.symm ▸ region,fields,brand.symm ▸ titles,hit,line,member,grant_⟩⟩

end ViveProofs.CoreSyntax.Linked

