-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Family.Integer

/-! A place remains a single cell through nested substitutions. Restore
    its selector delimiters before reading a static or runtime expression. -/
namespace Vive.Surface.Frame

namespace Selector

/-- Keep identifier characters, the private prefix and a marked index
    together. Field, index and code qualifiers form separate tokens. -/
def inName (c : Char) :=
  c.isAlphanum || c == '_' || c == '-' || c == '#' || c == '`' || c == '@'

open Lexer in
/-- Read a protected component with the lexer. Inside a private name,
    the backtick belongs to the name prefix. -/
def endAt (s : String) (pos : Nat) (live : pos < s.utf8ByteSize) : Offset pos := Id.run do
  let c := s.getUtf8Byte pos live
  let next := Offset.first pos
  if c == ascii ':' && byteAt s next == ascii ':' then return next.add 1
  if c == ascii '-' then return next
  let quote := ascii '`'
  if c == quote || (c == ascii '@' && byteAt s next == quote) then
    let start := if c == quote then next else next.add 1
    if let some (last,_) := quoteEnd s quote start 0 false then return last
  let stop := Text.scan s inName pos
  if h : pos < stop then return ⟨stop,h⟩
  return next

def parts (origin : Token) (s : String) (role : TokenRole) (pos : Nat) (out : List Token) : List Token :=
  if h : pos < s.utf8ByteSize then
    let next := endAt s pos h
    let text := s.extract ⟨pos⟩ ⟨next.val⟩
    let token := {origin with
      text
      role := if pos == 0 then role else origin.role
      width := if next.val == s.utf8ByteSize then origin.width else 0}
    parts origin s role next.val (token :: out)
  else out.reverse
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_lt_sub_left h (endAt s pos h).property

/-- Keep the index supplier without moving to another printed argument. -/
@[inline] def indexPart (key : Token) (site : Site) : SourcePart :=
  if key.ordinal == site.ordinal then site.part else (key.atCell site).part

/-- Restore the scope of each index without moving the generated row. -/
def origins : List Token → List Site → List Token
  | t :: key :: rest, site :: sites =>
    if t.text == "[" then
      t :: {key with sourceLine := site.sourceLine, sourceColumn := site.sourceColumn, part := indexPart key site} :: origins rest sites
    else t :: origins (key :: rest) (site :: sites)
  | ts, _ => ts

end Selector

def Family.operandCell (s : String) :=
  pathCell s || (integerCell? s).isSome

/-- Each part carries the position of the substituted name. Give the
    last part its width to preserve adjacency to the next token. -/
def Selector.plain (t : Token) : List Token :=
  let cell := integerCell? t.text
  if cell.isSome || Family.pathCell t.text then
    let (text,role) := match cell with
      | some (some ty,n) => (integerSpelling none n, TokenRole.integer ty)
      | some (none,n) => (integerSpelling none n,t.role)
      | _ => (t.text,t.role)
    if text.front.isDigit then [{t with text,role}] else Selector.parts t text role 0 []
  else [t]

def selectorParts (t : Token) : List Token :=
  match t.role with
  | .indexed keys => Selector.origins (Selector.parts {t with role := .ordinary} t.text .ordinary 0 []) keys
  | .catalog _ _ keys =>
    match Selector.parts {t with role := .ordinary} t.text .ordinary 0 [] with
    | [] => []
    | root :: tail => {root with role := t.role} :: Selector.origins tail keys
  | _ => Selector.plain t

private def selected (ts : Array Token) := Id.run do
  let mut field := false
  for t in ts do
    if (field && privateName t.text) || Family.pathCell t.text || integerCandidate t.text then return true
    field := t.text == "."
  return false

/-- A supplied place after a dot names its authored member. Split the
    spelling at selector boundaries and keep the root’s private address. -/
def Selector.following (previous : Option Token) (t : Token) : List Token :=
  if previous.any (·.text == ".") then
    match t.privateSpelling? t.text with
    | some s => parts {t with role := .ordinary} s .ordinary 0 []
    | none => selectorParts t
  else selectorParts t

def splitOperands (ts : Array Token) :=
  ts.foldl (fun out t => (Selector.following out.back? t).foldl Array.push out) (Array.mkEmpty ts.size)

/-- An initializer or a condition contains no trailing source marker. -/
def selectOperands (ts : Array Token) :=
  if selected ts then splitOperands ts else ts

/-- A complete body retains its marker and the original end position. -/
def selectPaths (ts : Array Token) : Array Token :=
  if selected ts then
    match ts.back? with
    | none => ts
    | some marker => (splitOperands ts.pop).push marker
  else ts

end Vive.Surface.Frame
