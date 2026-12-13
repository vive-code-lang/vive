-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Rows
import ViveProofs.CoreSyntax.File.Cursor

/-! A dedent leaves the next declaration available to the header reader. -/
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

def codeLine (d : Declaration) (r : Row) (words : List String) : Declaration :=
  if words.isEmpty then d else {d with body := d.body.push ⟨r.number,.text words,d.header.file,1⟩}

open Vive.Source.Rows (topLevel)

inductive MemberRows : Nat → Cursor → List Row → Declaration → Cursor → Declaration → Prop where
  | eof : MemberRows depth c [] d c d
  | end_ (stop : depth == 0 && topLevel r.slice) : MemberRows depth c (r::tail) d c d
  | next (ws : Unicode.Sentence r.slice.toString.toList words) (more : ¬(depth == 0 && topLevel r.slice))
      (rest : MemberRows (Vive.Source.Headers.memberDepth depth words) r.after tail (codeLine d r words) stop result) :
      MemberRows depth c (r::tail) d stop result

abbrev CodeRows := MemberRows 0

private theorem code_iff (read : Trace text c rows last) (h : CursorAt text c) :
    codeBody text c d (depth:=depth) = (stop,result) ↔ MemberRows depth c rows d stop result := by
  induction read generalizing d depth with
  | eof no =>
    rw [codeBody,dif_neg (Nat.not_lt.mpr no)]
    constructor
    · intro run; cases run; exact .eof
    · intro parse; cases parse; rfl
  | @step r more last c inside eq tail ih =>
    rw [codeBody,dif_pos inside,eq]
    let ws := lineTokens r.slice
    have auth : Authored text r := eq ▸ h.authored inside
    have lex := (auth.words ws).mp rfl
    have at_ : CursorAt text r.after := eq ▸ h.next inside
    change (if depth == 0 && topLevel r.slice then (c,d) else codeBody text r.after (codeLine d r ws) (depth:=Vive.Source.Headers.memberDepth depth ws)) = (stop,result) ↔ _
    constructor
    · intro run
      by_cases done_ : depth == 0 && topLevel r.slice
      · rw [if_pos done_] at run
        cases run; exact .end_ done_
      · rw [if_neg done_] at run
        exact .next lex done_ ((ih at_).mp run)
    · intro parse
      cases parse with
      | end_ stop => rw [if_pos stop]
      | next l cont rest =>
        have e := (auth.words _).mpr l
        rw [←e] at rest
        rw [if_neg cont]
        exact (ih at_).mpr rest

theorem codeBody_iff (h : CursorAt text c) :
    codeBody text c d = (stop,result) ↔ CodeRows c (remaining text c) d stop result := by
  obtain ⟨_,input⟩ := remaining_trace h
  exact code_iff input h

theorem MemberRows.resume (read : MemberRows depth c rows d stop result) (input : Trace text c rows last)
    (h : CursorAt text c) : CursorAt text stop := by
  induction read with
  | eof | end_ => exact h
  | next _ _ _ ih => cases input with | step inside eq more => exact ih more (eq ▸ h.next inside)

open Vive.Source (catalog Line)
open Vive.Source.Headers (codeDeclaration catalogDeclaration)

def CodeForm (text : String) (c : Cursor) (h : Line) (stop : Cursor) (d : Declaration) :=
  let form := catalog h.words
  if form.isInline then c = stop ∧ catalogDeclaration form h #[] = d
  else ∃ raw, CodeRows c (remaining text c) {header := h} stop raw ∧
    catalogDeclaration form h raw.body = d

theorem codeDeclaration_iff (h : CursorAt text c) :
    codeDeclaration text c line = (stop,d) ↔ CodeForm text c line stop d := by
  unfold CodeForm codeDeclaration
  dsimp only
  split
  · simp
  · constructor
    · generalize made : codeBody text c {header := line} = pair
      obtain ⟨s,raw⟩ := pair
      intro same
      cases same
      exact ⟨raw,(codeBody_iff h).mp made,rfl⟩
    · rintro ⟨raw,body,rfl⟩
      rw [(codeBody_iff h).mpr body]

theorem CodeForm.resume (read : CodeForm text c line stop d) (h : CursorAt text c) : CursorAt text stop := by
  unfold CodeForm at read
  dsimp only at read
  split at read
  · rw [←read.1]; exact h
  · obtain ⟨_,tail⟩ := remaining_trace h
    obtain ⟨_,rows,_⟩ := read
    exact rows.resume tail h

end ViveProofs.CoreSyntax.Headers
