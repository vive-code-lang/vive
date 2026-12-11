-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Rows
import ViveProofs.CoreSyntax.File.Cursor

/-! The preliminary code-group reader consumes nonempty token
    rows up to a declaration boundary. The indented form resumes
    on the boundary itself. An explicit marker consumes one row. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (Declaration lineTokens)
open Vive.Source.Rows (all Row Cursor)
open Vive.Source.Headers (codeBody)
open File (Authored CursorAt Document Trace)

def remaining (text : String) (c : Cursor) := (all text).toList.drop c.number

theorem remaining_trace (h : CursorAt text c) :
    ∃ stop, Trace text c (remaining text c) stop := by
  obtain ⟨rows,stop,doc⟩ := Document.exists text
  obtain ⟨pre,tail,eq,n,t⟩ := h.suffix doc
  refine ⟨stop,?_⟩
  simpa [remaining,doc.all,eq,←n] using t

def marker (r : Row) (words : List String) := !r.slice.front.isWhitespace && words == ["end"]

private theorem codeEnd_eq (h : Authored text r) :
    Vive.Source.codeEnd r.slice = marker r (lineTokens r.slice) := by
  unfold Vive.Source.codeEnd marker
  by_cases hit : lineTokens r.slice = ["end"]
  · simp only [hit,beq_self_eq_true,Bool.and_true]
    have lex := (h.words _).mp hit
    obtain ⟨_,pos⟩ := h.spelling
    rw [←h.window]
    generalize r.slice.toString.toList = chars at lex pos ⊢
    generalize e : ["end"] = words at lex
    cases lex with
    | eof | comment | left | right => simp at e
    | gap space _ =>
      rw [pos.front_window]
      rcases space with rfl | rfl | rfl | rfl <;> rfl
    | word w _ =>
      have token := congrArg String.toList (List.cons.inj e).1
      change ['e','n','d'] = _ :: _ at token
      rw [w.split,←token] at pos ⊢
      simp only [List.cons_append,List.nil_append] at pos ⊢
      rw [pos.front_window]
      rfl
  · simp [beq_eq_false_iff_ne.mpr hit]

def codeLine (d : Declaration) (r : Row) (words : List String) : Declaration :=
  if words.isEmpty then d else {d with body := d.body.push ⟨r.number,.text words,d.header.file,1⟩}

def closing (layout : Bool) (r : Row) (words : List String) :=
  if layout then Vive.Source.Rows.topLevel r.slice else marker r words

inductive CodeRows (layout : Bool) : Cursor → List Row → Declaration → Cursor → Declaration → Prop where
  | eof (allowed : layout) : CodeRows layout c [] d c d
  | end_ (ws : Unicode.Sentence r.slice.toString.toList words) (stop : closing layout r words) :
      CodeRows layout c (r::tail) d (if layout then c else r.after) d
  | next (ws : Unicode.Sentence r.slice.toString.toList words) (more : ¬closing layout r words)
      (rest : CodeRows layout r.after tail (codeLine d r words) stop result) :
      CodeRows layout c (r::tail) d stop result

private theorem code_iff (read : Trace text c rows last) (h : CursorAt text c) :
    codeBody text c d layout = .ok (stop,result) ↔ CodeRows layout c rows d stop result := by
  induction read generalizing d with
  | eof no =>
    rw [codeBody,dif_neg (Nat.not_lt.mpr no)]
    constructor
    · intro run
      split at run
      · cases run; exact .eof (by assumption)
      · cases run
    · intro parse
      cases parse with | eof allowed => simp [allowed,pure,Except.pure]
  | @step r more last c inside eq tail ih =>
    rw [codeBody,dif_pos inside,eq]
    let ws := lineTokens r.slice
    have auth : Authored text r := eq ▸ h.authored inside
    have lex := (auth.words ws).mp rfl
    have at_ : CursorAt text r.after := eq ▸ h.next inside
    have boundary : Vive.Source.codeBoundary layout r.slice = closing layout r ws := by
      rw [Vive.Source.codeBoundary,closing,codeEnd_eq auth]
    change (if Vive.Source.codeBoundary layout r.slice then .ok ((if layout then c else r.after),d)
      else codeBody text r.after (codeLine d r ws) layout) = .ok (stop,result) ↔ _
    rw [boundary]
    constructor
    · intro run
      by_cases done_ : closing layout r ws
      · rw [if_pos done_] at run
        cases run; exact .end_ lex done_
      · rw [if_neg done_] at run
        exact .next lex done_ ((ih at_).mp run)
    · intro parse
      cases parse with
      | end_ l stop =>
        have e := (auth.words _).mpr l
        rw [←e] at stop
        rw [if_pos stop]
      | next l cont rest =>
        have e := (auth.words _).mpr l
        rw [←e] at cont rest
        rw [if_neg cont]
        exact (ih at_).mpr rest

theorem codeBody_iff (h : CursorAt text c) :
    codeBody text c d layout = .ok (stop,result) ↔ CodeRows layout c (remaining text c) d stop result := by
  obtain ⟨_,input⟩ := remaining_trace h
  exact code_iff input h

theorem CodeRows.resume (read : CodeRows layout c rows d stop result) (input : Trace text c rows last)
    (h : CursorAt text c) : CursorAt text stop := by
  induction read with
  | eof => exact h
  | end_ =>
    split
    · exact h
    · cases input with | step inside eq _ => exact eq ▸ h.next inside
  | next _ _ _ ih => cases input with | step inside eq more => exact ih more (eq ▸ h.next inside)

open Vive.Source (catalog Line)
open Vive.Source.Headers (codeDeclaration catalogDeclaration)

def CodeForm (text : String) (c : Cursor) (h : Line) (stop : Cursor) (d : Declaration) :=
  let form := catalog h.words
  if form.isInline then c = stop ∧ catalogDeclaration form h (fun _ => #[]) = d
  else ∃ raw, CodeRows form.schema?.isSome c (remaining text c) {header := h} stop raw ∧
    catalogDeclaration form h (fun _ => raw.body) = d

theorem codeDeclaration_iff (h : CursorAt text c) :
    codeDeclaration text c line = .ok (stop,d) ↔ CodeForm text c line stop d := by
  unfold CodeForm codeDeclaration
  dsimp only
  split
  · simp [pure,Except.pure]
  · constructor
    · intro read
      simp only [pure_bind] at read
      obtain ⟨⟨s,raw⟩,made,h'⟩ := Vive.Core.Result.bind_ok read
      cases h'; exact ⟨raw,(codeBody_iff h).mp made,rfl⟩
    · rintro ⟨raw,body,rfl⟩
      rw [(codeBody_iff h).mpr body]; rfl

theorem CodeForm.resume (read : CodeForm text c line stop d) (h : CursorAt text c) : CursorAt text stop := by
  unfold CodeForm at read
  dsimp only at read
  split at read
  · rw [←read.1]; exact h
  · obtain ⟨_,tail⟩ := remaining_trace h
    obtain ⟨_,rows,_⟩ := read
    exact rows.resume tail h

end ViveProofs.CoreSyntax.Headers
