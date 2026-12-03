-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Physical rows crossed by a Surface block comment. A line feed
    reached by the scanner is a row boundary. A line feed consumed
    inside a maximal lexical span belongs to its enclosing comment. -/
namespace Vive.Surface.Lexer

/-- Find an opener in a byte range before starting a token scan. -/
def mayOpenBlock (source : String) (pos stop : Nat) : Bool :=
  if pos+1 < stop then
    if byteAt source pos == ascii '/' && byteAt source (pos+1) == ascii '*' then true
    else mayOpenBlock source (pos+1) stop
  else false
termination_by stop - pos

/-- Count the additional physical rows through the first exposed LF.
    A comment can close on a row that opens another block comment. -/
def joinedRows (source : String) (pos line column : Nat) : Except String Nat :=
  if inside : pos < source.utf8ByteSize then
    if source.getUtf8Byte pos inside == ascii '\n' then .ok line
    else scanStep source "" true pos line column inside fun i l c _ => joinedRows source i.val l c
  else .ok line
termination_by source.utf8ByteSize - pos
decreasing_by have := i.property; omega

/-- Number of subsequent row starts hidden by comments beginning on
    this row. Malformed spans remain the responsibility of the parser. -/
def continued (row : Substring) :=
  if mayOpenBlock row.str row.startPos.byteIdx row.stopPos.byteIdx then
    ((joinedRows row.str row.startPos.byteIdx 0 1).toOption).getD 0
  else 0

end Vive.Surface.Lexer
