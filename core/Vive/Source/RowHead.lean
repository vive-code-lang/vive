-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer.ASCII

/-! Physical-row dispatch observes the same whitespace boundaries as
    the source reader. Each keyword begins at the current position.
    The next word starts after its whole intervening gap. -/
namespace Vive.Source.RowHead
open Vive.Surface.Lexer (byteAt)

/-- Read the source byte at the cursor. The prefix test below bounds
    the whole keyword by the end of the row. -/
@[inline] def firstByte (s : Substring) := byteAt s.str s.startPos.byteIdx

/-- Check the bytes of a whole keyword from an aligned cursor. -/
def byteMatch (s : String) (i : Nat) (key : String) : Bool :=
  if h : i + key.utf8ByteSize ≤ s.utf8ByteSize then
    key.utf8ByteSize.all fun j hj => s.getUtf8Byte (i+j) (by omega) == key.getUtf8Byte j hj
  else false

/-- Physical and mixed declarations share the prefix test. Each
    reader then consumes its own whitespace or comment separator. -/
@[inline] def dropPrefix? (s : Substring) (key : String) : Option Substring :=
  let size := key.endPos.byteIdx
  if (key.isEmpty || firstByte s == byteAt key 0) && size ≤ s.bsize && byteMatch s.str s.startPos.byteIdx key then
    some {s with startPos := ⟨s.startPos.byteIdx + size⟩}
  else none

@[inline] def after? (s : Substring) (key : String) : Option Substring := do
  let tail ← dropPrefix? s key
  let next := tail.trimLeft
  if next.startPos != tail.startPos then some next else none

@[inline] def bare (s : Substring) := (after? s "pub").getD s

def begins (s : Substring) : List String → Bool
  | [] => true
  | k::ks => (after? s k).any (begins · ks)

end Vive.Source.RowHead
