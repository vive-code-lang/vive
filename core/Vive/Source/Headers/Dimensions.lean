-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments
import Vive.Source.Rows.Tokens
import Vive.Surface.Frame.Family.Binding
import Vive.Surface.Frame.Logical.Header

/-! Index declarations that can supply symbolic array counts before
    binding a file's headers. Substitution retains each count's site. -/
namespace Vive.Source.Headers
open Surface
open Rows (Row)
open Surface.Lexer (ascii)

private inductive CountScope where | plain | bracket | angles | argument

/-- Check for a possible count before lexing the complete logical row.
    A comment or closing delimiter beyond the first operator cannot
    cancel a count that continues onto the next line. -/
private def symbolic (row : Substring) :=
  let angles := fun state => state matches CountScope.angles | .argument
  let active := fun state => state matches CountScope.bracket | .argument
  Text.walkBytes row.str (min row.stopPos.byteIdx row.str.utf8ByteSize) (Nat.min_le_right ..)
    (fun _ state c =>
      active state && (c == ascii ':' || c == ascii '.' || Frame.TypeNames.countOperator c || c == ascii '('))
    (fun state c =>
      if c == ascii '[' || angles state && c == ascii ',' then if angles state then .argument else .bracket
      else if c == ascii '<' then .angles
      else if c == ascii ']' || c == ascii '>' then if angles state then .angles else .plain
      else state)
    (fun _ _ => true) (fun _ state => active state) row.startPos.byteIdx CountScope.plain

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

/-- Raw instructions can end a type application before a place or
    successor. Use their target slots, leaving place subscripts alone. -/
private def targetCounts? (r : Row) (ts : Array Token) : Option (Array Frame.Dimension.Count) := do
  guard (ts.any (·.text == "<"))
  let words := lineTokens r.slice
  let (label,body) := statement words
  let targets := Targets.indices body
  guard (!targets.isEmpty)
  let ranges := Id.run <| Rows.foldWords r words false [] fun spans i _ col w =>
    pure <| if targets.contains (i-label.isSome.toNat) && w.endsWith ">" then
      (col,col+w.length) :: spans else spans
  guard (!ranges.isEmpty)
  return (Frame.Dimension.uses ts).filter fun c =>
    let t := ts[c.owner]!
    t.line == r.number && ranges.any fun (start,stop) => start ≤ t.column && t.column < stop

/-- Read complete groups even when a count continues past the last
    opening delimiter. Resume after the lexer's last row. -/
def dimensions (src : String) (catalog : Thunk Frame.Codes) (known : String → Bool) : Frame.TypeNames :=
  scan (countPrefix src) {} {}
where
  collect (counts : Frame.TypeNames) (r : Row) : Frame.TypeNames × Rows.Extent := Id.run do
    unless symbolic r.slice || Rows.nesting r.slice 0 != 0 do return (counts,{})
    let .ok (ts,last) := Rows.tokens "" r | return (counts,{})
    -- An indented interface member has the same header positions as a function.
    let deeper := !Rows.topLevel r.slice && !ts[0]?.any (·.text == "fn")
    let header := if !deeper then (Frame.Logical.bodyMarker? ts).getD ts.size
      else if (ts.find? (fun t => t.text matches ":" | "(")).any (·.text == ":") then
        (ts.findIdx? (·.text == ":=")).getD ts.size
      else 0
    -- Only type applications, annotations and layout operands can
    -- introduce counts after an inline arrow.
    let candidates := if !deeper && header < ts.size && !ts.any (fun t => t.text matches "<" | ":" | ":=") header &&
        (Frame.RowBinding.layoutTypes ts .statement).isEmpty then ts.extract 0 header else ts
    let targets? := if deeper && header == 0 then targetCounts? r ts else none
    let uses := targets?.getD (Frame.RowBinding.typedCounts candidates deeper header)
    let next := uses.foldl (fun env c =>
      if c.isPrefix ts[c.first]! then env else Frame.Dimension.bind catalog.get known env (ts.extract c.first c.stop)) counts
    return (next,r.after.extent last)
  scan (stop : Nat) (c : Rows.Cursor) (counts : Frame.TypeNames) : Frame.TypeNames :=
    if _h : c.byte < stop then
      let row := c.row src
      let (next,extra) := collect counts row
      scan stop (row.after.advance extra) next
    else counts
  termination_by stop - c.byte
  decreasing_by
    have hrow := Rows.lineEnd_ge src c.byte
    simp only [Rows.Cursor.advance,Rows.Row.after,Rows.Cursor.row]
    omega

/-- An inline expression uses the same type positions as a block. -/
def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token :=
  let headerEnd := (Frame.Logical.bodyMarker? ts).getD ts.size
  Id.run (Frame.Dimension.substitute ts (Frame.RowBinding.typedCounts ts false headerEnd) (Frame.Dimension.bound? env))

end Vive.Source.Headers
