-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Source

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

end Vive.Source
