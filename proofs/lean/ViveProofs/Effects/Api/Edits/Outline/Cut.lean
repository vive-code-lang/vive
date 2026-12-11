-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.BodyRange
import ViveProofs.Text.Document.Slice
import ViveProofs.Text.Document.Site

/-! Convert the body's token pair to the half-open Unicode offsets
    used by the single-file editor. Every authored effect token lies
    in the part of the source preceding that interval. -/
namespace ViveProofs.Effects.Api.Edits.Outline
open Vive.Surface
open ViveProofs.Parser.Declarations (Editable)
open Text.Document
open Grammar.Lexer (Window)

/-- Zero-based Unicode offset of a one-based line and column. -/
def offset (text : String) (s : Site) := (lines text)[s.line-1]! + s.column - 1

theorem at_offset {text : String} (parts : text.toList = pre ++ rest) (live : rest ≠ []) (loc : site = here pre) :
    offset text site = pre.length := by
  obtain ⟨_,_,n,h,eq,_⟩ := position_of_parts parts live
  obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [offset,loc,getElem!_pos (lines text) _ b,e,←eq]

private theorem start_offset {text : String} (w : Window (.atPosition 1 1) text.toList a b) (real : a.text.data ≠ []) (last : b.text.data ≠ []) :
    offset text a.toSite + a.text.length ≤ offset text b.toSite := by
  obtain ⟨pre,gap,post,parts,l,r⟩ := w
  have x := at_offset (text := text) (pre := pre) (rest := a.text.toList ++ gap ++ b.text.toList ++ post)
    (by simp only [parts,List.append_assoc]) (by simp [real]) l
  have y := at_offset (text := text) (pre := pre ++ a.text.toList ++ gap) (rest := b.text.toList ++ post)
    (by simp only [parts,List.append_assoc]) (by simp [last]) r
  rw [x,y,List.length_append,List.length_append]
  exact Nat.le_add_right _ _

def bodyText (a b : Token) (gap : List Char) := a.text.toList ++ gap ++ b.text.toList

structure Cut (text : String) (f : FunctionDecl) (a b : Token) (pre gap post : List Char) : Prop where
  tokens : Editable text f a b
  parts : text.toList = pre ++ bodyText a b gap ++ post
  start : offset text a.toSite = pre.length
  stop : offset text b.toSite + 1 = pre.length + (bodyText a b gap).length

theorem cut (w : Editable text f a b) : ∃ pre gap post, Cut text f a b pre gap post := by
  obtain ⟨pre,gap,post,parts,l,r⟩ := w.window
  have first : a.text.data ≠ [] := by rcases w.delimiters with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have last : b.text.data ≠ [] := by rcases w.delimiters with ⟨_,e⟩|⟨_,e⟩ <;> simp [e]
  have width : b.text.toList.length = 1 := by rcases w.delimiters with ⟨_,e⟩|⟨_,e⟩ <;> simp [e]
  have all : text.toList = pre ++ bodyText a b gap ++ post := by rw [parts];simp [bodyText,List.append_assoc]
  have begin_ := at_offset (text := text) (pre := pre) (rest := bodyText a b gap ++ post)
    (by rw [all,List.append_assoc]) (by simp [bodyText,first]) l
  have end_ := at_offset (text := text) (rest := b.text.toList ++ post) (by rw [parts,List.append_assoc]) (by simp [last]) r
  exact ⟨pre,gap,post,w,all,begin_,by rw [end_];simp only [bodyText,List.length_append,width];omega⟩

theorem Cut.selected (h : Cut text f a b pre gap post) :
    fragment text (offset text a.toSite) (offset text b.toSite + 1) = String.mk (bodyText a b gap) := by
  rw [h.start,h.stop]
  exact fragment_of_parts h.parts

theorem Cut.replaced (h : Cut text f a b pre gap post) (body : List Char) :
    text.toList.take (offset text a.toSite) ++ body ++ text.toList.drop (offset text b.toSite + 1) =
      pre ++ body ++ post := by
  rw [h.start,h.stop,h.parts,←List.length_append,List.drop_left,List.append_assoc pre (bodyText a b gap) post,List.take_left]

theorem Cut.retained (h : Cut text f a b pre gap post) (annotated : f.effects = some xs) :
    ∃ bang close : Token, bang.text = "!" ∧ close.text = "}" ∧
      Window (.atPosition 1 1) text.toList bang close ∧
      offset text bang.toSite < offset text close.toSite ∧ offset text close.toSite < pre.length ∧
      ∀ grant ∈ xs, grant.text = "spawn" ∧ offset text bang.toSite < offset text grant.toSite ∧
        offset text grant.toSite + grant.text.length ≤ offset text close.toSite := by
  obtain ⟨bang,close,bl,cl,spell,pair,grants⟩ := h.tokens.annotated xs annotated
  have header := start_offset spell (by simp [bl]) (by simp [cl])
  have before := start_offset pair (by simp [cl]) (by rcases h.tokens.delimiters with ⟨e,_⟩|⟨e,_⟩ <;> simp [e])
  rw [h.start,cl] at before
  rw [bl] at header
  refine ⟨bang,close,bl,cl,spell,header,before,?_⟩
  intro grant mem
  obtain ⟨g,x,y⟩ := grants grant mem
  have begin_ := start_offset x (by simp [bl]) (by simp [g])
  rw [bl] at begin_
  exact ⟨g,begin_,start_offset y (by simp [g]) (by simp [cl])⟩

end ViveProofs.Effects.Api.Edits.Outline
