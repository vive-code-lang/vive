-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Physical rows crossed by a Surface block comment. A line feed
    reached by the scanner is a row boundary. A line feed consumed
    inside a maximal lexical span belongs to its enclosing comment. -/
namespace Vive.Surface.Lexer

@[inline] def opensNote (source : String) (pos : Nat) :=
  byteAt source pos == ascii '/' && (byteAt source (pos+1) == ascii '*' || byteAt source (pos+1) == ascii '/')

/-- A slash followed by a star or another slash starts a comment. -/
def mayOpenNote (source : String) (pos stop : Nat) : Bool :=
  scan pos (min stop source.utf8ByteSize) (Nat.min_le_right ..)
where
  scan (pos limit : Nat) (bound : limit ≤ source.utf8ByteSize) :=
    Text.walkBytes source limit bound
      (fun _ slash b => slash && (b == ascii '*' || b == ascii '/'))
      (fun _ b => b == ascii '/') (fun _ _ => true) (fun _ _ => false)
      (pos+1) (byteAt source pos == ascii '/')

structure CommentRange where
  first : Nat
  stop : Nat
  deriving Inhabited

structure LineInfo where
  count : Nat := 0
  visible : Bool := false
  ranges : Array CommentRange := #[]

def LineInfo.add (info : LineInfo) (first stop line : Nat) (text : Option String) (comment : Bool) : LineInfo :=
  { count := line
    visible := info.visible || text.isSome
    ranges := if comment then info.ranges.push ⟨first,stop⟩ else info.ranges }

/-- Inspect maximal spans through the first exposed LF. A comment
    can close on a row that opens another block comment. -/
def inspectLine (source : String) (pos column : Nat) (info : LineInfo) (origin := 0) : Except String LineInfo :=
  if inside : pos < source.utf8ByteSize then
    if source.getUtf8Byte pos inside == ascii '\n' then .ok info
    else scanStep source "" pos (origin+info.count) column inside fun i l c t =>
      inspectLine source i.val c (info.add pos i.val (l-origin) t (opensNote source pos)) origin
  else .ok info
termination_by source.utf8ByteSize - pos
decreasing_by have := i.property; omega

def lineInfo (row : Substring) (origin := 0) : Except String LineInfo :=
  if mayOpenNote row.str row.startPos.byteIdx row.stopPos.byteIdx then
    inspectLine row.str row.startPos.byteIdx 1 {} origin
  else .ok {}

end Vive.Surface.Lexer
