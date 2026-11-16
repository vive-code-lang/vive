-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std
import Vive.Source.Signature

namespace Vive.Source

structure Line where
  number : Nat
  words : List String
  file : Option String := none
  column : Nat := 1
  deriving Inhabited, Repr

def Line.location (ln : Line) := (ln.file.map (· ++ ": ") |>.getD "") ++ s!"line {ln.number}"

def Line.problem (ln : Line) (message : String) : Except String α :=
  .error s!"{ln.location}: {message}"

/-- Core's lexical delimiters are ASCII. Keep UTF-8 source between them
    in place until a token ends. -/
def tokens (s : String) : List String := scan 0 0 0 false false []
where
  keep (start stop : Nat) (ws : List String) :=
    if start == stop then ws else s.extract ⟨start⟩ ⟨stop⟩ :: ws

  scan (start pos depth : Nat) (quoted escaped : Bool) (ws : List String) : List String :=
    if h : pos < s.utf8ByteSize then
      let c := s.getUtf8Byte pos h
      let next := pos+1
      if quoted then
        scan start next depth (escaped || c != '"'.toNat.toUInt8) (!escaped && c == '\\'.toNat.toUInt8) ws
      else if c == '"'.toNat.toUInt8 then scan start next depth true false ws
      else if c == '#'.toNat.toUInt8 then (keep start pos ws).reverse
      else if depth == 0 && (c == '('.toNat.toUInt8 || c == ')'.toNat.toUInt8) then
        scan next next depth false false ((if c == '('.toNat.toUInt8 then "(" else ")") :: keep start pos ws)
      else if depth == 0 && (c == 32 || c == 9 || c == 13 || c == 10) then
        scan next next depth false false (keep start pos ws)
      else
        let depth := if c == '<'.toNat.toUInt8 then depth+1 else if c == '>'.toNat.toUInt8 then depth-1 else depth
        scan start next depth false false ws
    else (keep start pos ws).reverse
  termination_by s.utf8ByteSize - pos

def lineEnd (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    if s.getUtf8Byte i h == '\n'.toNat.toUInt8 then i else lineEnd s (i+1)
  else i
termination_by s.utf8ByteSize - i

structure Procedure where
  name : String
  frame : Signature
  cold : Bool
  deriving Repr, Inhabited

/-- Labels name the following instruction, including an instruction written
    on the same line. PC assignment happens after the owning lowering expands it. -/
def statement (words : List String) : Option String × List String :=
  match words with
  | head :: tail => if head.endsWith ":" then (some (head.dropRight 1),tail) else (none,words)
  | [] => (none,[])

/-- One complete top-level declaration. Block bodies retain their lexical
    lines; interpretation of a table row, frame field or instruction belongs
    to the declaration which owns it. -/
structure Declaration where
  header : Line
  body : Array Line := #[]
  procedure : Option Procedure := none
  deriving Inhabited

def Declaration.words (d : Declaration) : List String :=
  match d.header.words with
  | "private" :: rest | "policy" :: rest => rest
  | words => words

def Declaration.isPrivate (d : Declaration) := d.header.words.head? == some "private"

structure Module where
  file : Option String
  declarations : Array Declaration := #[]
  dependencies : List String := []
  deriving Inhabited

def Module.imports (m : Module) : List String :=
  m.declarations.toList.filterMap fun d => match d.header.words with
    | ["import", name] => some name
    | _ => none

end Vive.Source
