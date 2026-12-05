-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Closing
import ViveProofs.Parser.Frames.Enclosure

/-! Source grammar for an indented interface, implementation or dynamic
    receiver. The physical first line supplies the declaration header;
    each subsequent token-bearing line supplies members. -/
namespace ViveProofs.Parser.Frames.Indented
open Vive.Surface
open Frame.Interface (indented)
open Vive.Source (Declaration)
open Declarations (except_bind_ok)

def visibility (s : Cursor) := (token s).text == "private"
def head (s : Cursor) := if visibility s then advance s else s

def Members (scope : Frame.Interface.HeaderScope) (file : Option String) (s : Cursor) (ds : Array Declaration) :=
  ∃ t, Interfaces.Form scope file (visibility s) (head s) ds t ∧ (token t).text = "<eof>"

private theorem read_iff (s : Cursor) :
    (∃ t, Reads (do Frame.Interface.parse file (← accept "private") scope <* expect "<eof>") s ds t) ↔ Members scope file s ds := by
  unfold Members head visibility
  have normalized : ((token s).text == "private") = decide ((token s).text = "private") := Bool.eq_iff_iff.mpr (by simp)
  by_cases priv : (token s).text = "private" <;>
    simp [priv,normalized,accept_bind,seqLeft_eq_bind,Interfaces.parse_iff,and_assoc,exists_and_left,exists_and_right]
  all_goals
    constructor
    · rintro ⟨_,_,u,h,eof,_,rfl⟩; exact ⟨u,h,eof⟩
    · rintro ⟨u,h,eof⟩; exact ⟨_,_,u,h,eof,rfl,rfl⟩

def Source (scope : Frame.Interface.HeaderScope) (file : Option String) (text : String) (first : Nat) (ds : Array Declaration) :=
  let path := file.getD "<source>"
  ∃ ts, Headers.Scanned path first text ts ∧ Members scope file (cursor path first ts) ds

/-- The actual parser succeeds exactly when located tokens from the
mixed scanner, delimited at physical line boundaries, have an
interface, implementation or dynamic binding derivation. -/
theorem indented_iff : indented file text first scope = .ok ds ↔ Source scope file text first ds := by
  simp only [Source,indented_eq,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff,Headers.Scanned,
    Prod.exists,finish_iff,pure,Except.pure,Except.ok.injEq,exists_and_right,exists_and_left,
    exists_eq_right,read_iff]

private theorem token_origin (s : Cursor) : (head s).tokens = s.tokens := by
  unfold head
  split <;> rfl

theorem exact_end (form : Interfaces.Form scope file (visibility s) (head s) ds t) (term : Declarations.Terminated s.tokens) :
    (token t).text = "<eof>" ↔ t.pos+1 = s.tokens.size := by
  have eq := form.span.tokens.trans (token_origin s)
  have ok := eq.symm ▸ term
  have bound := (form.close.live ok).inside
  rw [←eq]
  simpa [token,bound] using ok.index (Array.getElem?_eq_getElem bound)

noncomputable abbrev start (file : Option String) := cursor (file.getD "<source>")

/-- The member grammar consumes the entire enclosed source up to
its unique original EOF. -/
theorem complete_iff (scan : Headers.Scanned (file.getD "<source>") first text ts) :
    let s := start file first ts
    indented file text first scope = .ok ds ↔ ∃ t, Interfaces.Form scope file (visibility s) (head s) ds t ∧ t.pos+1 = s.tokens.size := by
  dsimp only
  have read := Grammar.Lexer.lexMixed_ok_iff.mpr scan
  rw [indented_iff]
  constructor
  · rintro ⟨raw,lexed,t,form,eof⟩
    cases Except.ok.inj ((Grammar.Lexer.lexMixed_ok_iff.mpr lexed).symm.trans read)
    exact ⟨t,form,(exact_end form (whole scan).2).mp eof⟩
  · rintro ⟨t,form,last⟩
    exact ⟨ts,scan,t,form,(exact_end form (whole scan).2).mpr last⟩

/-- The selected alternatives determine the exact emitted declaration
list, including the tag order of a closed dynamic receiver. -/
theorem dynamic_iff (scan : Headers.Scanned (file.getD "<source>") first text ts)
    (name : (token (head (start file first ts))).text = "dynamic") :
    let s := start file first ts
    indented file text first scope = .ok ds ↔ ∃ t,
      Interfaces.Dynamic file (Interfaces.marks (visibility s)) (advance (head s)) ds t ∧ t.pos+1 = s.tokens.size := by
  simpa [Interfaces.Form,name] using complete_iff (scope := scope) (ds := ds) scan

end ViveProofs.Parser.Frames.Indented
