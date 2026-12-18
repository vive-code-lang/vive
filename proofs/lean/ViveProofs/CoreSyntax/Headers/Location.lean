-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Dimensions
import ViveProofs.CoreSyntax.Headers.Continued
import ViveProofs.CoreSyntax.Headers.CountPrefix
import ViveProofs.CoreSyntax.Headers.Frame
import ViveProofs.Parser.Headers.Point
import ViveProofs.CoreSyntax.File.Fields

/-! The header collection uses the physical row and its lexical
    defaults and the resolved dimensions.
    Its published declaration points to the actual keyword in
    that row, measured in Unicode scalar columns. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (Line)
open Vive.Source.Headers (Context dimensionTokens)
open Vive.Source.Rows (all)
open Vive.Surface.Frame (TypeNames)
open Vive.Core.Result (bind_ok)
open Parser.Headers (Tokens Point Initial Keyword)

open Vive.Source.Headers (assemblyHeader assemblyPrefix coreBody? CoreBody)

private theorem continued (start : Initial ts x)
    (read : Vive.Source.Rows.continued path r ts = .ok full) : Initial full x := by
  unfold Vive.Source.Rows.continued at read
  dsimp only at read
  split at read
  · cases read; exact start
  rename_i open_
  have live : 2 < ts.size := by
    by_cases short : ts.size ≤ 2
    · have empty : ts.extract 2 ts.size = #[] := Array.extract_eq_empty_of_le (by omega)
      rw [Array.foldl_eq_foldlM,Array.foldlM_start_stop,empty] at open_
      simp at open_
    · omega
  simp only [pure_bind] at read
  obtain ⟨⟨more,_⟩,_,done⟩ := bind_ok read
  cases done
  have kept {i : Nat} (hi : i < 2) : (ts.pop ++ more)[i]? = ts[i]? := by
    simp [Array.getElem?_append,Array.getElem?_pop,show i < ts.size-1 by omega]
  simpa only [Initial,Parser.Headers.Direct.word,kept (i := 0) (by omega),kept (i := 1) (by omega)] using start

theorem Dimensions.initial (h : Initial ts x) : Initial (dimensionTokens env ts) x := by
  have first {t : Vive.Surface.Token} (hit : ts[0]? = some t) : (dimensionTokens env ts)[0]? = some t :=
    Dimensions.before_start hit (by simp)
  rcases h with ⟨hit,no⟩ | ⟨pub,hit⟩
  · exact .inl ⟨first hit,no⟩
  obtain ⟨p,at_,word⟩ := Option.map_eq_some.mp pub
  refine .inr ⟨by simp [Parser.Headers.Direct.word,first at_,word],Dimensions.before_start hit ?_⟩
  intro j hi
  rw [show j = 0 by omega,getElem!_def,at_]
  simp [word]

private theorem authored (ctx : Context) (start : Initial ts x) :
    ∃ y, Initial (ctx.authored ts) y ∧ y.toSite = x.toSite ∧ y.text = x.text := by
  unfold Context.authored
  split
  · exact ⟨x,start,rfl,rfl⟩
  have marked (f : Vive.Surface.Token → Vive.Surface.Token)
      (kept : ∀ t, (f t).toSite = t.toSite ∧ (f t).text = t.text) :
      ∃ y, Initial (ts.map f) y ∧ y.toSite = x.toSite ∧ y.text = x.text := by
    refine ⟨f x,?_,kept x⟩
    rcases start with ⟨hit,no⟩ | ⟨pub,hit⟩
    · exact .inl ⟨by simp [hit],by rwa [(kept x).2]⟩
    obtain ⟨p,at_,word⟩ := Option.map_eq_some.mp pub
    exact .inr ⟨by simp [Parser.Headers.Direct.word,at_,(kept p).2,word],by simp [hit]⟩
  apply marked
  intro t
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

private theorem core_initial (initial : Initial ts x) :
    Initial ((coreBody? ts).elim ts (·.header ts)) x := by
  cases coreBody? ts with
  | none => exact initial
  | some b =>
    have kept {t : Vive.Surface.Token} {i : Nat} (hi : i < 2) (hit : ts[i]? = some t) :
        (b.header ts)[i]? = some t := by
      have full := (Array.getElem?_eq_some_iff.mp hit).1
      have width := b.afterKeyword
      have live : i < (ts.extract 0 b.first).size := by rw [Array.size_extract]; omega
      simp only [CoreBody.header,Array.getElem?_push,Nat.ne_of_lt live,live,↓reduceIte]
      simpa [Array.getElem?_extract,show i < min b.first ts.size by omega, full] using hit
    rcases initial with ⟨hit,no⟩|⟨pub,hit⟩
    · exact .inl ⟨kept (by omega) hit,no⟩
    obtain ⟨t,prev,word⟩ := Option.map_eq_some.mp pub
    exact .inr ⟨Option.map_eq_some.mpr ⟨t,kept (by omega) prev,word⟩,kept (by omega) hit⟩

private theorem first (initial : Initial ts x) :
    ∃ y, Initial (if assemblyPrefix ts then #[ts[0]!.toSite.token "fn"] ++ ts.extract 2 ts.size
      else (coreBody? ts).elim ts (·.header ts)) y ∧
      y.toSite = x.toSite ∧ (Keyword y → Keyword x) := by
  by_cases asm : assemblyPrefix ts
  · rw [if_pos asm]
    unfold assemblyPrefix at asm
    rcases initial with ⟨hit,_⟩ | ⟨pub,_⟩
    · have kind : Keyword x := by simp [hit] at asm; simp [Keyword,asm]
      obtain ⟨ok,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
      refine ⟨ts[0].toSite.token "fn",.inl ⟨?_,by change "fn" ≠ "pub"; decide⟩,rfl,fun _ => kind⟩
      simp [Array.getElem?_append,getElem!_pos ts 0 ok]
    · cases at_ : ts[0]? <;> simp_all [Parser.Headers.Direct.word]
  · rw [if_neg asm]
    exact ⟨x,core_initial initial,rfl,id⟩

private theorem core_retained (bound : (b : CoreBody).bind h = .ok raw)
    (site : Point path file line text h.declaration.header) (has : h.declaration.procedure = some p) :
    Point path file line text raw.declaration.header ∧ ∃ q, raw.declaration.procedure = some q := by
  unfold CoreBody.bind at bound
  dsimp only at bound
  split at bound
  · split at bound
    · cases bound
    · split at bound
      · cases bound
      · simp only [pure_bind] at bound
        obtain ⟨name,_,done⟩ := bind_ok bound
        split at done <;> cases done <;>
          exact ⟨⟨site.file,site.number,site.spelling⟩, by simp [Vive.Source.Declaration.withFrame,has]⟩
  · cases bound

private theorem retained {flag : Bool} {core : Option CoreBody}
    (wrap : (if flag then assemblyHeader ts h else core.elim (pure h) (·.bind h)) = .ok raw)
    (site : Point path file line text h.declaration.header) (has : h.declaration.procedure = some p) :
    Point path file line text raw.declaration.header ∧ ∃ q, raw.declaration.procedure = some q := by
  split at wrap
  · unfold assemblyHeader at wrap
    obtain ⟨_,_,ok⟩ := bind_ok wrap
    cases ok
    exact ⟨⟨site.file,site.number,site.spelling⟩,p,has⟩
  · cases core with
    | none => cases wrap; exact ⟨site,p,has⟩
    | some b => exact core_retained wrap site has

theorem Read.point (h : Read ctx s r raw) (one : '\n' ∉ r.slice.toString.toList) :
    Point ctx.path ctx.file r.number r.slice.toString (renamed ctx s raw).declaration.header := by
  obtain ⟨ts,read,_,h,reader,wrap⟩ := h
  obtain ⟨tokens,scanned,next_⟩ := bind_ok read
  obtain ⟨head,lex,more⟩ := bind_ok scanned
  cases next_
  have parsed := Parser.Headers.parseTokens_iff.mp reader
  have scan := Grammar.Lexer.lex_ok_iff.mp lex
  have same : ∀ x, Initial (ctx.authored tokens) x → Initial (ctx.prepareTokens tokens) x := by
    intro x before
    unfold Context.prepareTokens
    dsimp only
    split
    · exact before
    · exact Dimensions.initial before
  have origin := parsed.point scan one fun x before => by
    obtain ⟨y,marked,site,word⟩ := authored ctx (continued before more)
    obtain ⟨z,start,at_,kind⟩ := first (same y marked)
    exact ⟨z,start,at_.trans site,by simpa only [Keyword,word] using kind⟩
  obtain ⟨p,has,_⟩ := parsed.procedure
  obtain ⟨first,_,proc⟩ := retained wrap origin has
  simp only [renamed,TypeNames.declaration,proc]
  split
  · exact first
  exact ⟨first.file,first.number,first.spelling⟩

private theorem single {i : Nat} (hit : (all text)[i]? = some r) : '\n' ∉ r.slice.toString.toList := by
  have rows := (Text.splitOn_iff text '\n').mp rfl
  exact rows.clean _ (List.mem_of_getElem? (File.field hit))

def SourcePoint (text : String) (file : Option String) (n : Nat) (line : Line) :=
  ∃ r, (all text)[n-1]? = some r ∧ r.number = n ∧ Point (file.getD "<source>") file n r.slice.toString line

theorem Bound.point (b : Bound text file exports types locate p codes) (hit : p.headers[n]? = some h) :
    SourcePoint text file n h.declaration.header := by
  obtain ⟨_,r,_,_,index,num,_,_,read,rfl⟩ := b.logical_origin hit
  have point := read.point (single index)
  rw [num] at point
  exact ⟨r,index,num,point⟩

theorem Prepared.point (b : Prepared text file deps exports types p codes) (hit : p.headers[n]? = some h) :
    SourcePoint (input text p) file n h.declaration.header := by
  rcases b with ⟨_,bound⟩|⟨e,raw,_,bound,rfl⟩
  · simp only [input,bound.unexpanded]
    exact bound.point hit
  · exact bound.point hit

theorem header_site (run : Vive.Source.prepareFrame text file deps exports types codes = .ok p)
    (hit : p.headers[n]? = some h) : SourcePoint (input text p) file n h.declaration.header :=
  (prepareFrame_iff.mp run).point hit

end ViveProofs.CoreSyntax.Headers
