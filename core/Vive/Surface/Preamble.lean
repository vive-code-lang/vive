-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Recognize the leading module preamble before selecting the
    physical, mixed or value parser. The declaration parser checks
    the complete name and body after this lexical dispatch. -/
namespace Vive.Surface.Preamble

def skip (text : String) (pos : Nat) : Option Nat :=
  if h : pos < text.utf8ByteSize then
    match Lexer.leading text true pos 1 1 h with
    | .skip i _ _ => skip text i.val
    | .unfinished => none
    | .visible _ => some pos
  else some pos
termination_by text.utf8ByteSize - pos
decreasing_by have := i.property; omega

def tail (text : String) (pos : Nat) : Substring := ⟨text,⟨pos⟩,text.endPos⟩

def identifier (c : Char) := c.isAlphanum || c == '_'
def qualified (c : Char) := identifier c || c == '.'

def keyword (text : String) (pos : Nat) (word : String) : Option Nat := do
  let rest ← (tail text pos).dropPrefix? word.toSubstring
  if !rest.isEmpty && identifier rest.front then none else some rest.startPos.byteIdx

def following (text : String) (pos : Nat) (word : String) : Option Nat := do
  skip text (← keyword text pos word)

/-- A module reference may contain comments or whitespace on either
    side of a dot. A gap cannot join two parts of an identifier. -/
def qualifiedName (text : String) (pos : Nat) (name : String) (gap : Bool) : Option String :=
  if live : pos < text.utf8ByteSize then
    match Lexer.leading text true pos 1 1 live with
    | .skip i _ _ => qualifiedName text i.val name true
    | .unfinished => none
    | .visible _ =>
      let c := text.get ⟨pos⟩
      if c == ';' then if name.isEmpty then none else some name
      else if qualified c && (!gap || c == '.' || name.back == '.') then
        qualifiedName text (text.next ⟨pos⟩).byteIdx (name.push c) false
      else none
  else none
termination_by text.utf8ByteSize - pos
decreasing_by
  · have := i.property; omega
  · exact Nat.sub_lt_sub_left live (String.lt_next text ⟨pos⟩)

def finish (text : String) (pos : Nat) : Option String := qualifiedName text pos "" false

/-- A Core frame declaration can itself be named `module`.
    The semicolon distinguishes the Surface preamble. -/
def name? (text : String) (framed := true) : Option String := do
  let start ← skip text 0
  let pos ← if framed then following text start "frame" else some start
  finish text (← following text pos "module")

/-- Route an incomplete leading comment to the Surface parser for
    its diagnostic, as well as a standalone `module` keyword. -/
def value (text : String) :=
  match skip text 0 with
  | none => true
  | some pos => (keyword text pos "module").isSome

/-- The editor and file loader share the braced module dispatch, including
    incomplete value preambles that need the Surface parser's diagnostic. -/
def present (text : String) : Bool :=
  value text || (name? text).isSome

end Vive.Surface.Preamble
