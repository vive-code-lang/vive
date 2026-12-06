-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import ViveProofs.CoreSyntax.File.Cursor

/-! The preliminary code-group reader consumes nonempty token
    rows through the first unindented end. The output cursor is
    exactly the row following that marker. -/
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

def codeLine (d : Declaration) (r : Row) (words : List String) : Declaration :=
  if words.isEmpty then d else {d with body := d.body.push ⟨r.number,.text words,d.header.file,1⟩}

inductive CodeRows : List Row → Declaration → Cursor → Declaration → Prop where
  | end_ (ws : Unicode.Sentence r.slice.toString.toList words) (stop : marker r words) :
      CodeRows (r::tail) d r.after d
  | next (ws : Unicode.Sentence r.slice.toString.toList words) (more : ¬marker r words)
      (rest : CodeRows tail (codeLine d r words) stop result) : CodeRows (r::tail) d stop result

private theorem code_iff (read : Trace text c rows last) (h : CursorAt text c) :
    codeBody text c d = .ok (stop,result) ↔ CodeRows rows d stop result := by
  induction read generalizing d with
  | eof no =>
    rw [codeBody,dif_neg (Nat.not_lt.mpr no)]
    constructor <;> intro e <;> cases e
  | @step r more last c inside eq tail ih =>
    rw [codeBody,dif_pos inside,eq]
    let ws := lineTokens r.slice
    have auth : Authored text r := eq ▸ h.authored inside
    have lex := (auth.words ws).mp rfl
    have at_ : CursorAt text r.after := eq ▸ h.next inside
    change (if marker r ws then .ok (r.after,d) else codeBody text r.after (codeLine d r ws)) = .ok (stop,result) ↔ _
    constructor
    · intro run
      split at run
      · cases run; exact .end_ lex (by assumption)
      · exact .next lex (by assumption) ((ih at_).mp run)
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
    codeBody text c d = .ok (stop,result) ↔ CodeRows (remaining text c) d stop result := by
  obtain ⟨_,input⟩ := remaining_trace h
  exact code_iff input h

theorem CodeRows.resume (read : CodeRows rows d stop result) (input : Trace text c rows last) (h : CursorAt text c) :
    CursorAt text stop := by
  induction read generalizing c with
  | end_ => cases input with | step inside eq _ => exact eq ▸ h.next inside
  | next _ _ _ ih => cases input with | step inside eq more => exact ih more (eq ▸ h.next inside)

open Vive.Source (Line inlineCodeRow?)
open Vive.Source.Headers (codeDeclaration)

def inlineGroup (header : Line) (opts members : List String) : Declaration :=
  {header := {header with content := .text opts},body := #[{header with content := .text members}]}

/-- The inline form consumes its header row exactly once. The block
    form continues the original walk through its explicit marker. -/
def CodeForm (text : String) (c : Cursor) (h : Line) (stop : Cursor) (d : Declaration) : Prop :=
  match inlineCodeRow? h.words with
  | none => CodeRows (remaining text c) {header := h} stop d
  | some (opts,members) => members ≠ [] ∧ c = stop ∧ inlineGroup h opts members = d

theorem codeDeclaration_iff (h : CursorAt text c) :
    codeDeclaration text c line = .ok (stop,d) ↔ CodeForm text c line stop d := by
  unfold CodeForm codeDeclaration
  cases inlineCodeRow? line.words with
  | none => simpa [bind,Except.bind] using codeBody_iff (d := {header := line}) (stop := stop) (result := d) h
  | some pair =>
    obtain ⟨opts,members⟩ := pair
    cases members <;> simp [inlineGroup,Line.problem,pure,Except.pure]

theorem CodeForm.resume (read : CodeForm text c line stop d) (h : CursorAt text c) : CursorAt text stop := by
  unfold CodeForm at read
  split at read
  · obtain ⟨_,tail⟩ := remaining_trace h
    exact read.resume tail h
  · rw [←read.2.1]
    exact h

end ViveProofs.CoreSyntax.Headers
