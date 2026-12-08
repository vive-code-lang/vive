-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Instruction
import Vive.Core.IR.ValueType
import Std
import Vive.Source.Signature
import Vive.Source.RecordSyntax

namespace Vive.Source

structure Line where
  number : Nat
  content : Vive.Source.Instruction
  file : Option String := none
  column : Nat := 1
  deriving Inhabited, Repr

def Line.words (ln : Line) := ln.content.words

def Line.location (ln : Line) := (ln.file.map (· ++ ": ") |>.getD "") ++ s!"line {ln.number}"

def Line.problem (ln : Line) (message : String) : Except String α :=
  .error s!"{ln.location}: {message}"

namespace LineLexer

@[inline] def ascii (c : Char) := c.toNat.toUInt8

def whitespace (b : UInt8) := b == ascii ' ' || b == ascii '\t' || b == ascii '\r' || b == ascii '\n'

/-- Unquoted words end at whitespace, parentheses or a comment. A quoted string
    or a nested type argument keeps its delimiters and spaces in the same word. -/
def scan (s : String) (first stop : Nat) (valid : stop ≤ s.utf8ByteSize) : List String :=
  words first []
where
  byte (i : Nat) (h : i < stop) := s.getUtf8Byte i (Nat.lt_of_lt_of_le h valid)
  tokenEnd (i depth : Nat) (quoted escaped : Bool) : Nat :=
    if h : i < stop then
      let c := byte i h
      if quoted then tokenEnd (i+1) depth (escaped || c != ascii '"') (!escaped && c == ascii '\\')
      else if c == ascii '"' then tokenEnd (i+1) depth true false
      else if c == ascii '#' || (depth == 0 && (whitespace c || c == ascii '(' || c == ascii ')')) then i
      else tokenEnd (i+1) (if c == ascii '<' then depth+1 else if c == ascii '>' then depth-1 else depth) false false
    else i
  termination_by stop - i
  words (i : Nat) (out : List String) : List String :=
    if h : i < stop then
      let c := byte i h
      if whitespace c then words (i+1) out
      else if c == ascii '#' then out.reverse
      else if c == ascii '(' || c == ascii ')' then words (i+1) ((if c == ascii '(' then "(" else ")") :: out)
      else
        let end_ := max (i+1) (tokenEnd (i+1) (if c == ascii '<' then 1 else 0) (c == ascii '"') false)
        words end_ (s.extract ⟨i⟩ ⟨end_⟩ :: out)
    else out.reverse
  termination_by stop - i
  decreasing_by all_goals omega

end LineLexer

def lineTokens (line : Substring) : List String :=
  LineLexer.scan line.str line.startPos.byteIdx (min line.stopPos.byteIdx line.str.utf8ByteSize) (Nat.min_le_right ..)

def tokens (s : String) := lineTokens s.toSubstring

def lineEnd (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    if s.getUtf8Byte i h == '\n'.toNat.toUInt8 then i else lineEnd s (i+1)
  else i
termination_by s.utf8ByteSize - i

inductive WordArithmetic where
  | checked | wrapping
  deriving BEq, Inhabited, DecidableEq

/-- Complete lexical policy of a logical body. A declaration or header
    pin chooses both its word operations and its floating operators. -/
structure ArithmeticMode where
  word : WordArithmetic
  ambient : Bool := false
  deriving DecidableEq, Inhabited

def ArithmeticMode.checked : ArithmeticMode := ⟨.checked, false⟩
def ArithmeticMode.wrapping : ArithmeticMode := ⟨.wrapping, false⟩

def ArithmeticMode.read? (word : String) (ambient : Bool := false) : Option ArithmeticMode :=
  match word with
  | "checked" => some ⟨.checked, ambient⟩
  | "wrapping" => some ⟨.wrapping, ambient⟩
  | _ => none

def ArithmeticMode.parse? : List String → Option ArithmeticMode
  | [word] => ArithmeticMode.read? word
  | [word, "ambient"] => ArithmeticMode.read? word true
  | _ => none

def ArithmeticMode.text (m : ArithmeticMode) :=
  let word := if m.word == .checked then "checked" else "wrapping"
  if m.ambient then word ++ " ambient" else word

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
  peer? : Option String := none
  localHeader? : Option Bool := some true
  header : Line
  body : Array Line := #[]
  procedure : Option Procedure := none
  /-- Authored scalar type when lowering a positional column to its physical
      word encodings. A package needs the type for indexed reads by importers. -/
  tableType? : Option String := none
  /-- Source constructor arguments omitted at a call site. These values
      travel with the declaration alongside its ordinary layout. -/
  fieldDefaults? : Option (List (String × Int)) := none
  /-- Nominal spelling and literal overrides. After lowering, only the
      generated checked constructor carries this grant. -/
  emptyValue? : Option (String × List (String × Int)) := none
  sourceName? : Option String := none
  sourceSlots : List (String × String) := []
  /-- Lexical place aliases at authored labels, before Core resolves its slots. -/
  labelPlaces : List (String × List (String × String)) := []
  /-- Resolved arithmetic for an authored logical body. Moving the body
      can pin the mode at this column if it was inherited. -/
  wordArithmetic : Option ArithmeticMode := none
  arithmeticColumn : Nat := 0
  /-- Absent declarations consulted during body elaboration. A package consumer
      may select a different target when any of these become visible. -/
  missingCalls? : Option (List String) := none
  missingTypes? : Option (List String) := none
  /-- Interface selection depends on bindings for this receiver and method. -/
  memberLookups? : Option (List (Core.Ty × String)) := none
  deriving Inhabited

def Declaration.words (d : Declaration) : List String :=
  match d.header.words with
  | "private" :: rest | "policy" :: rest => rest
  | words => words

def Declaration.isPrivate (d : Declaration) := d.header.words.head? == some "private"

def Declaration.issuedIn (d : Declaration) (path : String) :=
  if d.localHeader? == some true && d.header.file == some path then some path else none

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
