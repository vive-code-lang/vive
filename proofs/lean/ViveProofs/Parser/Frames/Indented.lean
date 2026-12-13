-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Interfaces
import ViveProofs.Parser.Frames.Enclosure

/-! Source grammar for an indented interface, implementation or dynamic
    receiver. Each logical row supplies a header or member. -/
namespace ViveProofs.Parser.Frames.Indented
open Vive.Surface
open Frame.Interface (indented)
open Vive.Source (Declaration)

def visibility (s : Cursor) := (token s).text != "pub"
def head (s : Cursor) := if visibility s then s else advance s

def Members (scope : Frame.HeaderScope) (file : Option String) (s : Cursor) (ds : Array Declaration) :=
  ∃ t, Interfaces.Form scope file (visibility s) (head s) ds t ∧ (token t).text = "<eof>"

private theorem read_iff (s : Cursor) :
    (∃ t, Reads (do Frame.Interface.parse file (!(← accept "pub")) scope <* expect "<eof>") s ds t) ↔ Members scope file s ds := by
  unfold Members head visibility
  have normalized : ((token s).text != "pub") = decide ((token s).text ≠ "pub") := Bool.eq_iff_iff.mpr (by simp)
  by_cases priv : (token s).text = "pub" <;>
    simp [priv,normalized,accept_bind,seqLeft_eq_bind,Interfaces.parse_iff,and_assoc,exists_and_left,exists_and_right]
  all_goals
    constructor
    · rintro ⟨_,_,u,h,eof,_,rfl⟩; exact ⟨u,h,eof⟩
    · rintro ⟨u,h,eof⟩; exact ⟨_,_,u,h,eof,rfl,rfl⟩

def Source (scope : Frame.HeaderScope) (file : Option String) (text : String) (first : Nat) (ds : Array Declaration)
    (types? : Option Vive.Surface.TypeLookup := none) :=
  let path := file.getD "<source>"
  ∃ ts, Headers.Scanned path first text ts ∧ Members scope file (cursor path first ts types?) ds

/-- The parser succeeds exactly when the tokens grouped into logical
    rows have an interface, implementation or dynamic binding derivation. -/
theorem indented_iff : indented file text first scope types? = .ok ds ↔ Source scope file text first ds types? := by
  simp only [Source,indented_eq,except_bind_ok_iff,Grammar.Lexer.lex_ok_iff,Headers.Scanned,
    Prod.exists,finish_iff,pure,Except.pure,Except.ok.injEq,exists_and_right,exists_and_left,
    exists_eq_right,read_iff]

private def Ends (t : Cursor) := ∃ u, (token u).text = "<line>" ∧ advance u = t

private theorem rowsEnd (h : Declarations.Series more (Interfaces.Row r) s xs t) : Ends s → Ends t := by
  induction h with
  | stop _ => exact id
  | next _ row _ ih =>
    obtain ⟨_,_,line,rfl⟩ := row
    exact fun _ => ih ⟨_,line,rfl⟩

private theorem groupEnd (h : Interfaces.Group r s xs t) : Ends t :=
  rowsEnd h.2 ⟨_,h.1,rfl⟩

private theorem protocolEnd (h : Interfaces.Protocol scope file vis s ds t) : Ends t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,group,_⟩ := h
  exact groupEnd group

private theorem formEnd (h : Interfaces.Form scope file priv s ds t) : Ends t := by
  unfold Interfaces.Form at h
  split at h
  · exact protocolEnd h
  · obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,_,group,_⟩,_⟩ := h
    exact groupEnd group
  · unfold Interfaces.Dynamic at h
    split at h
    · obtain ⟨_,methods,_⟩ := h
      exact protocolEnd methods
    · obtain ⟨_,_,_,_,_,_,_,line,_,_,rfl⟩ := h
      exact ⟨_,line,rfl⟩
  · contradiction

private theorem token_origin (s : Cursor) : (head s).tokens = s.tokens := by
  unfold head
  split <;> rfl

theorem exact_end (form : Interfaces.Form scope file (visibility s) (head s) ds t) (term : Declarations.Terminated s.tokens) :
    (token t).text = "<eof>" ↔ t.pos+1 = s.tokens.size := by
  have eq := form.span.tokens.trans (token_origin s)
  have ok := eq.symm ▸ term
  obtain ⟨u,line,rfl⟩ := formEnd form
  have tag : (token u).text ≠ "<eof>" := by simp [line]
  have bound := ((show Declarations.Terminated u.tokens from ok).at tag |>.take tag).inside
  rw [←eq]
  simpa [token,bound] using ok.index (Array.getElem?_eq_getElem bound)

noncomputable abbrev start (file : Option String) (first : Nat) (ts : Array Token) (types? : Option TypeLookup := none) :=
  cursor (file.getD "<source>") first ts types?

/-- The member grammar consumes the entire enclosed source up to
its unique original EOF. -/
theorem complete_iff (scan : Headers.Scanned (file.getD "<source>") first text ts) :
    let s := start file first ts types?
    indented file text first scope types? = .ok ds ↔ ∃ t, Interfaces.Form scope file (visibility s) (head s) ds t ∧ t.pos+1 = s.tokens.size := by
  dsimp only
  have read := Grammar.Lexer.lex_ok_iff.mpr scan
  rw [indented_iff]
  constructor
  · rintro ⟨raw,lexed,t,form,eof⟩
    cases Except.ok.inj ((Grammar.Lexer.lex_ok_iff.mpr lexed).symm.trans read)
    exact ⟨t,form,(exact_end form (whole scan types?).2).mp eof⟩
  · rintro ⟨t,form,last⟩
    exact ⟨ts,scan,t,form,(exact_end form (whole scan types?).2).mpr last⟩

/-- An open dynamic contract determines its descriptor and method headers. -/
theorem dynamic_iff (scan : Headers.Scanned (file.getD "<source>") first text ts)
    (name : (token (head (start file first ts types?))).text = "dynamic") :
    let s := start file first ts types?
    indented file text first scope types? = .ok ds ↔ ∃ t,
      Interfaces.Dynamic scope file (Interfaces.marks (visibility s)) (advance (head s)) ds t ∧ t.pos+1 = s.tokens.size := by
  simpa [Interfaces.Form,name] using complete_iff (scope := scope) (ds := ds) (types? := types?) scan

end ViveProofs.Parser.Frames.Indented
