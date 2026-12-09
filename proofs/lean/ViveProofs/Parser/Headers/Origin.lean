-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Source
import ViveProofs.Parser.Headers.First
import ViveProofs.Grammar.Lexer.Programs

/-! A procedure's reported source position is the first original
    token after the optional public marker, through every rewrite. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor Site)
open Declarations (Terminated)

theorem Binding.first (h : Binding path ts exported_ (raw,p)) (start : ts[0]? = some x) :
    raw[0]? = some (x.toSite.token "fn") := by
  have form : ∃ i j, raw = externalTokens ts i j := by
    unfold Binding at h
    split at h
    · obtain ⟨_,_,_,route⟩ := h
      split at route
      · obtain ⟨_,_,_,eq⟩ := route
        exact ⟨_,_,(Prod.mk.inj eq).1.symm⟩
      · obtain ⟨_,_,eq⟩ := route
        exact ⟨_,_,(Prod.mk.inj eq).1.symm⟩
    · obtain ⟨_,i,_,target,_,_,cfg,_,eq⟩ := h
      exact ⟨_,_,(Prod.mk.inj eq).1.symm⟩
  obtain ⟨_,_,rfl⟩ := form
  obtain ⟨ok,rfl⟩ := Array.getElem?_eq_some_iff.mp start
  simp [externalTokens,Array.getElem?_append,getElem!_pos ts 0 ok]

theorem Preparation.first (h : Preparation path ts prep) (start : (spelling ts)[0]? = some x) :
    ∃ y, prep.tokens[0]? = some y ∧ y.toSite = x.toSite := by
  unfold Preparation at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,bind,rfl⟩ := h
    exact ⟨_,bind.first start,rfl⟩
  · obtain ⟨_,_,_,_,_,permit,raw,rfl⟩ := h
    exact ⟨_,raw.first (readPeer_first permit start),rfl⟩

theorem Tokens.site (h : Tokens path file ts table defaults qualifier out) (start : (spelling ts)[0]? = some x) :
    out.declaration.header.file = file ∧ out.declaration.header.number = x.line ∧ out.declaration.header.column = x.column := by
  obtain ⟨_,prep,norm,subst,_,_,read,posted⟩ := h
  change Procedure file defaults {path,tokens := norm} _ _ at read
  obtain ⟨y,initial,site⟩ := prep.first start
  have some_ : norm[0]? = some y := subst.first initial
  have head : token {path,tokens := norm} = y := by simp [token,some_]
  obtain ⟨_,_,where_,row,col⟩ := read.procedure
  rw [head] at row col
  exact ⟨posted.site.1.trans where_, (posted.site.2.1.trans row).trans (congrArg Site.line site),
    (posted.site.2.2.trans col).trans (congrArg Site.column site)⟩

@[simp] theorem explicit_first (ts : Array Token) : (Vive.Surface.Frame.Logical.explicitHeader ts)[0]? = ts[0]? := by
  unfold Vive.Surface.Frame.Logical.explicitHeader
  by_cases live : 0 < ts.size
  · split <;> simp [Array.getElem?_append,live,getElem!_pos ts 0 live]
  · simp [Vive.Surface.Frame.Logical.implicitHeader,getElem?_neg ts 0 live]

def Initial (ts : Array Token) (x : Token) :=
  (ts[0]? = some x ∧ x.text ≠ "pub") ∨ (Direct.word ts 0 = some "pub" ∧ ts[1]? = some x)

theorem initial (h : Terminated ts) : ∃ x, Initial ts x ∧ (spelling ts)[0]? = some x := by
  have here := h.nonempty
  have head := Array.getElem?_eq_getElem here
  by_cases pub : ts[0].text = "pub"
  · have notEnd : ts[0].text ≠ "<eof>" := by simp [pub]
    have hi : 1 ≠ ts.size := fun e => notEnd ((h.index head).mpr e)
    have next : 1 < ts.size := by omega
    refine ⟨ts[1],.inr ⟨by simp [Direct.word,head,pub],by simp [next]⟩,?_⟩
    simp [spelling,exported,head,pub,next,Array.getElem?_extract,show 0 < ts.size-1 by omega]
  · exact ⟨ts[0],.inl ⟨head,pub⟩,by simp [spelling,exported,head,pub]⟩

theorem Scanned.terminated (h : Scanned path line text ts) : Terminated ts := by
  have read := Grammar.Lexer.lexMixed_ok_iff.mpr h
  exact ⟨Grammar.Lexer.lexMixed_back read,fun pos => Grammar.Lexer.lexMixed_eof_iff read pos⟩

theorem Source.site (h : Source path file line text table defaults qualifier out) :
    ∃ ts x, Scanned path line text ts ∧ Initial ts x ∧
      out.declaration.header.file = file ∧ out.declaration.header.number = x.line ∧ out.declaration.header.column = x.column := by
  obtain ⟨ts,scanned,parsed⟩ := h
  obtain ⟨t,orig,start⟩ := initial scanned.terminated
  exact ⟨ts,t,scanned,orig,parsed.site start⟩

end ViveProofs.Parser.Headers
