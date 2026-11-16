-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

structure State where
  cursor : Cursor
  signature : Source.Signature
  file : Option String
  lines : Array Source.Line := #[]
  locals : Array String := #[]
  bindings : Std.HashMap String String := {}
  types : Std.HashMap String String := {}
  scope : Std.HashSet String := {}
  nested : Bool := false
  reserved : Std.HashSet String := {}
  loopTargets : List (String × String) := []
  serial : Nat := 0

abbrev Compile := Pass State

@[inline] def syntaxP (p : Parse α) : Compile α := fun st =>
  match p st.cursor with
  | .ok a c => .ok a {st with cursor := c}
  | .error e _ => .error e st

@[inline] def peek := syntaxP Surface.peek
@[inline] def peekAt (n : Nat) := syntaxP (Surface.peekAt n)
@[inline] def take := syntaxP Surface.take
@[inline] def expect (s : String) := syntaxP (Surface.expect s)
@[inline] def accept (s : String) := syntaxP (Surface.accept s)
def problem (t : Token) (msg : String) : Compile α := syntaxP (Surface.syntaxError t msg)

def emit (site : Site) (words : List String) : Compile Unit := do
  modify fun st => {st with lines := st.lines.push ⟨site.line,words,st.file,site.column⟩}

private def fresh : Compile String := do
  let st ← get
  let mut i := st.serial
  while st.reserved.contains s!"_frame{i}" do i := i+1
  modify fun s => {s with serial := i+1}
  return s!"_frame{i}"

def freshLabel := fresh

private def localSlot (name ty : String) : Compile Unit := do
  let word := if ty.isEmpty then name else name ++ ":" ++ ty
  modify fun st => {st with locals := st.locals.push word, types := st.types.insert name ty}

def freshSlot (ty : String) : Compile String := do
  let n ← fresh
  localSlot n ty
  return n

def freshWord := freshSlot "word"

def declare (name : Token) (ty : String) : Compile String := do
  let st ← get
  if st.scope.contains name.text then problem name s!"duplicate local '{name.text}'"
  let n ← if st.nested || st.types.contains name.text then fresh else pure name.text
  localSlot n ty
  modify fun s => {s with
    bindings := s.bindings.insert name.text n
    scope := s.scope.insert name.text
    cursor := {s.cursor with placeNames := s.cursor.placeNames.insert name.text}}
  return n

def resolve (name : String) : Compile String := return (← get).bindings.getD name name

def placeType (name : String) : Compile (Option String) := do
  return (← get).types[← resolve name]?

def withScope (action : Compile α) : Compile α := do
  let st ← get
  modify fun s => {s with scope := {},nested := true}
  let result ← action
  modify fun s => {s with
    bindings := st.bindings
    scope := st.scope
    nested := st.nested
    cursor := {s.cursor with placeNames := st.cursor.placeNames}}
  return result

/-- Only the base and index/count slots of a window are local references.
    Field paths and type arguments otherwise preserve their source spelling. -/
def resolveArgument (s : String) : Compile String := do
  if let [base,rest] := s.splitOn "[" then
    if rest.endsWith "]" then
      let indexes ← (rest.dropRight 1 |>.splitOn ",").mapM resolve
      return (← resolve base) ++ "[" ++ String.intercalate "," indexes ++ "]"
  return ← resolve s

def wordsUntil (stops : List String) : Compile String := syntaxP <| parseWord stops

def name : Compile Token := do
  let t ← take
  let s := symbolText t
  unless Identifier.valid s (allowHyphen := true) do problem t "expected a place or label name"
  return {t with text := s}

def arguments : Compile (List String) := syntaxP parseArguments

end Vive.Surface.Frame
