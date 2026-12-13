-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LocalNames
import Vive.Source.Comments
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

/-- The count reader stops at a second comma or an inner dimension.
    Only lex a row when one count can contain a symbolic expression. -/
private def symbolic (row : Substring) : Bool := Id.run do
  let mut i := (row.dropWhile fun c => c != '<' && c != '[').startPos
  let mut close : Option Char := none
  let mut expression := false
  while i < row.stopPos do
    let c := row.str.get i
    i := row.str.next i
    match c with
    | '[' | ',' =>
      close := some (if c == '[' then ']' else '>')
      expression := false
    | ':' | '.' | '+' | '-' | '*' | '/' | '%' | '(' => expression := true
    | ']' | '>' =>
      if expression && close == some c then return true
      close := none
    | _ => pure ()
  return false

/-- Symbolic counts can occur in any body or header in the final expansion. -/
def dimensions (src : String) (catalog : Thunk Frame.Codes) (caller : Symbols) : Frame.TypeNames :=
  Rows.foldl src collect {} {}
where
  collect (counts : Frame.TypeNames) (r : Row) : Frame.TypeNames := Id.run do
    unless symbolic r.slice do return counts
    let .ok ts := lex "" r.slice.toString r.number | return counts
    let uses := Frame.Dimension.uses ts
    return uses.foldl (fun env (i,stop) => Frame.Dimension.bind catalog.get env (ts.extract i stop) caller) counts

/-- An index in an inline expression uses its lexical values. -/
def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token :=
  let headerEnd := (Frame.Logical.bodyMarker? ts).getD ts.size
  Id.run (Frame.Dimension.substitute ts headerEnd (Frame.Dimension.bound? env))

end Vive.Source.Headers
