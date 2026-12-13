-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LocalNames
import Vive.Source.Comments
import Vive.Source.Rows.Tokens
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.VariantCodes

/-! Index declarations that can supply symbolic array counts before
    binding a file's headers. Substitution retains each count's site. -/
namespace Vive.Source.Headers
open Surface hiding Cursor
open Rows (Cursor Row)

/-- Indexed headers keep their physical source interval even when
    a catalog supplies its first row of fields on the header. -/
structure HeaderRow extends Row where
  within : slice.startPos.byteIdx ≤ slice.str.utf8ByteSize
  ends : slice.stopPos.byteIdx = lineEnd slice.str slice.startPos.byteIdx

instance : Inhabited HeaderRow := ⟨⟨Cursor.row {} "",Nat.le_refl _,rfl⟩⟩

structure CodeRows where
  localCases : Array HeaderRow := #[]
  groups : Array HeaderRow := #[]

/-- Collect declarations while skipping instruction labels in physical bodies. -/
def declarations (src : String) : CodeRows := Id.run do
  let mut info : CodeRows := {}
  let mut cursor : Cursor := {}
  let mut section_ := Rows.Section.declarations
  while live : cursor.byte < src.utf8ByteSize do
    let r : HeaderRow := ⟨cursor.row src,Nat.le_of_lt live,rfl⟩
    cursor := r.toRow.after
    let (next,header) := section_.advance r.slice
    let group := header && (codesHead r.slice || staticTable r.slice || staticCodes r.slice || Frame.variantHead r.slice)
    section_ := next
    if group then
      if !RowHead.begins r.slice ["pub"] || RowHead.begins r.slice ["pub","opaque"] then info := {info with localCases := info.localCases.push r}
      else info := {info with groups := info.groups.push r}
  return info

open Surface.Lexer (ascii)

/-- Check for a possible count before lexing the complete logical row.
    A comment or closing delimiter beyond the first operator cannot
    cancel a count that continues onto the next line. -/
private def symbolic (row : Substring) :=
  scan row.str row.startPos.byteIdx (min row.stopPos.byteIdx row.str.utf8ByteSize)
    (Nat.min_le_right ..) false false
where
  scan (src : String) (i stop : Nat) (bound : stop ≤ src.utf8ByteSize)
      (angles count : Bool) : Bool :=
    if h : i < stop then
      let c := src.getUtf8Byte i (by omega)
      if c == ascii '[' || angles && c == ascii ',' then scan src (i+1) stop bound angles true
      else if c == ascii '<' then scan src (i+1) stop bound true false
      else if !count || c == ascii ']' || c == ascii '>' then scan src (i+1) stop bound angles false
      else if c == ascii ':' || c == ascii '.' || c == ascii '+' || c == ascii '-' ||
          c == ascii '*' || c == ascii '/' || c == ascii '%' || c == ascii '(' then true
      else scan src (i+1) stop bound angles count
    else count
  termination_by stop-i

/-- A continuation can introduce a count absent from its opening row.
    Bind each lexical group once, with the sites of all its operands. -/
def dimensions (src : String) (catalog : Thunk Frame.Codes) (caller : Symbols) : Frame.TypeNames :=
  (Rows.foldl src collect {} ({},0)).1
where
  collect (state : Frame.TypeNames × Nat) (r : Row) := Id.run do
    if r.number ≤ state.2 then return state
    unless symbolic r.slice || Rows.nesting r.slice 0 != 0 do return state
    let .ok (ts,last) := Rows.tokens "" r | return state
    let uses := Frame.Dimension.uses ts
    let counts := uses.foldl (fun env (i,stop) => Frame.Dimension.bind catalog.get env (ts.extract i stop) caller) state.1
    return (counts,last.number)

/-- An index in an inline expression uses its lexical values. -/
def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token :=
  let headerEnd := (Frame.Logical.bodyMarker? ts).getD ts.size
  Id.run (Frame.Dimension.substitute ts headerEnd fun _ => Frame.Dimension.bound? env)

end Vive.Source.Headers
