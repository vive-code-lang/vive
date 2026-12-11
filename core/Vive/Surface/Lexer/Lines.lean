-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Physical rows crossed by a Surface block comment. A line feed
    reached by the scanner is a row boundary. A line feed consumed
    inside a maximal lexical span belongs to its enclosing comment. -/
namespace Vive.Surface.Lexer

@[inline] def opensBlock (source : String) (pos : Nat) := byteAt source pos == ascii '/' && byteAt source (pos+1) == ascii '*'

/-- Test the second byte first. Only a slash there can start an
    overlapping opener, so other misses skip both bytes. -/
def mayOpenBlock (source : String) (pos stop : Nat) : Bool :=
  scan (pos+1) (min stop source.utf8ByteSize) (Nat.min_le_right ..)
where
  scan (i limit : Nat) (bound : limit ≤ source.utf8ByteSize) : Bool :=
    if inside : i < limit then
      let next := source.getUtf8Byte i (by omega)
      if next == ascii '*' && source.getUtf8Byte (i-1) (by omega) == ascii '/' then true
      else if next == ascii '/' then scan (i+1) limit bound
      else scan (i+2) limit bound
    else false
  termination_by limit - i

structure BlockRange where
  first : Nat
  stop : Nat
  deriving Inhabited

structure LineInfo where
  count : Nat := 0
  visible : Bool := false
  closesTable : Bool := false
  blocks : Array BlockRange := #[]

def LineInfo.add (info : LineInfo) (first stop line : Nat) (text : Option String) (block : Bool) : LineInfo :=
  { count := line
    visible := info.visible || text.isSome
    closesTable := info.closesTable || text == some "]"
    blocks := if block then info.blocks.push ⟨first,stop⟩ else info.blocks }

/-- Inspect maximal spans through the first exposed LF. A comment
    can close on a row that opens another block comment. -/
def inspectLine (source : String) (pos column : Nat) (info : LineInfo) : Except String LineInfo :=
  if inside : pos < source.utf8ByteSize then
    if source.getUtf8Byte pos inside == ascii '\n' then .ok info
    else scanStep source "" true pos info.count column inside fun i l c t =>
      inspectLine source i.val c (info.add pos i.val l t (opensBlock source pos))
  else .ok info
termination_by source.utf8ByteSize - pos
decreasing_by have := i.property; omega

def startsNote (r : Substring) :=
  let s := r.trimLeft
  (s.dropPrefix? "//".toSubstring).isSome || (s.dropPrefix? "/*".toSubstring).isSome

/-- Number of following physical rows in a complete standalone
    slash comment. Every lexical span up to the next exposed LF
    must be trivia, including on the closing row. -/
def noteRows? (row : Substring) : Option Nat := do
  guard (startsNote row)
  let info ← (inspectLine row.str row.startPos.byteIdx 1 {}).toOption
  guard (!info.visible)
  return info.count

def joinedRows (source : String) (pos line column : Nat) :=
  (inspectLine source pos column {count:=line}).map LineInfo.count

def lineInfo (row : Substring) (table := false) :=
  if table || mayOpenBlock row.str row.startPos.byteIdx row.stopPos.byteIdx then
    ((inspectLine row.str row.startPos.byteIdx 1 {}).toOption).getD {}
  else {}

/-- Number of subsequent row starts hidden by comments beginning on
    this row. Malformed spans remain the responsibility of the parser. -/
def continued (row : Substring) := (lineInfo row).count

end Vive.Surface.Lexer
