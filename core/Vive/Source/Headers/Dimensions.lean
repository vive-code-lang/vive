-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Binding
import Vive.Surface.Frame.Logical.Header

/-! Resolve array counts when a header supplies its type operands. -/
namespace Vive.Source.Headers
open Surface
open Surface.Lexer (ascii)

/-- Byte offset after the last `[` or `<`, or zero if neither occurs.
    Groups starting at or beyond this offset have no array counts. -/
def countPrefix (s : String) := scan s.utf8ByteSize (Nat.le_refl _)
where
  scan (n : Nat) (bound : n ≤ s.utf8ByteSize) : Nat :=
    if h : n > 0 then
      let c := s.getUtf8Byte (n-1) (by omega)
      if c == ascii '[' || c == ascii '<' then n else scan (n-1) (by omega)
    else 0
  termination_by n

/-- Physical types in a file can share sizes with the same spelling.
    The type reader resolves generated operands at their own token sites. -/
private def spellings (file : Thunk Frame.Codes) (s : String) (last : Nat) : Frame.Dimension.SpellingIndex file := scan 0 0 0 false {}
where
  scan (i start angles : Nat) (op : Bool) (seen : Frame.Dimension.SpellingIndex file) : Frame.Dimension.SpellingIndex file :=
    if i ≥ last && start == 0 && angles == 0 then seen else
    if h : i < s.utf8ByteSize then
      let c := s.getUtf8Byte i h
      if c == ascii '<' then scan (i+1) 0 (angles+1) false seen
      else if c == ascii '[' || c == ascii ',' && angles != 0 then scan (i+1) (i+1) angles false seen
      else if c == ascii ']' || c == ascii '>' then
        let seen := if op then seen.insert (s.extract ⟨start⟩ ⟨i⟩).trim ⟨_,rfl⟩ else seen
        scan (i+1) 0 (if c == ascii '>' then angles-1 else angles) false seen
      else
        let op := op || start != 0 && (Frame.TypeNames.countOperator c || c == ascii ':' || c == ascii '.' || c == ascii '(')
        scan (i+1) start angles op seen
    else seen
  termination_by s.utf8ByteSize-i

def dimensions (src : String) (catalog : Thunk Frame.Codes) (known : String → Bool) (generated := false) : Frame.TypeNames :=
  let stop := countPrefix src
  if stop == 0 then {} else if generated then Frame.Dimension.scope catalog known else
  let names := spellings catalog src stop
  if names.isEmpty then {} else Frame.Dimension.scope catalog known (some names)

/-- An inline expression uses the same type positions as a block. -/
def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token :=
  let headerEnd := (Frame.Logical.bodyMarker? ts).getD ts.size
  Id.run (Frame.Dimension.substitute ts (Frame.RowBinding.typedCounts ts false headerEnd) (Frame.Dimension.bound? env))

end Vive.Source.Headers
