-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Physical-row dispatch observes the same whitespace boundaries as
    the source reader. Each keyword begins at the current position.
    The next word starts after its whole intervening gap. -/
namespace Vive.Source.RowHead

/-- Physical and mixed declarations share the prefix test. Each
    reader then consumes its own whitespace or comment separator. -/
@[inline] def dropPrefix? (s : Substring) (key : String) : Option Substring :=
  let size := key.endPos.byteIdx
  if (key.isEmpty || s.front == key.front) && size ≤ s.bsize && s.str.substrEq s.startPos key 0 size then
    some {s with startPos := ⟨s.startPos.byteIdx + size⟩}
  else none

def after? (s : Substring) (key : String) : Option Substring := do
  let tail ← dropPrefix? s key
  if !tail.isEmpty && tail.front.isWhitespace then some tail.trimLeft else none

def begins (s : Substring) : List String → Bool
  | [] => true
  | k::ks => (after? s k).any (begins · ks)

end Vive.Source.RowHead
