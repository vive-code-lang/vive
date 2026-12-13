-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LocalNames
import Vive.Surface.Frame.ColumnTypes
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

/-- The comment mask is shared across rows. A physical instruction
    label can have the same spelling as a declaration. -/
def declarations (src : String) (hidden := Thunk.mk fun _ => Comments.hidden src) : CodeRows := Id.run do
  let mut info : CodeRows := {}
  let mut cursor : Cursor := {}
  let mut section_ := Rows.Section.declarations
  while live : cursor.byte < src.utf8ByteSize do
    let r : HeaderRow := ⟨cursor.row src,Nat.le_of_lt live,rfl⟩
    cursor := r.toRow.after
    let (next,header) := section_.advance r.slice
    let defaults := header && Frame.ColumnTypes.starts r.slice
    let group := header && (codesHead r.slice || staticTable r.slice || staticCodes r.slice || Frame.variantHead r.slice)
    if (next != section_ || group || defaults) && !hidden.get.contains r.number then
      section_ := next
      if defaults then info := {info with groups := info.groups.push r, localCases := info.localCases.push r}
      if group then
        if !RowHead.begins r.slice ["pub"] || RowHead.begins r.slice ["pub","opaque"] then info := {info with localCases := info.localCases.push r}
        else info := {info with groups := info.groups.push r}
  return info

/-- Symbolic counts can occur in any body or header in the final expansion. -/
def dimensions (src : String) : Array (Array Token) :=
  Rows.foldl src collect {} #[]
where
  collect (counts : Array (Array Token)) (r : Row) := Id.run do
    let text := r.slice.dropWhile fun c => c != '<' && c != '['
    if text.isEmpty then return counts
    -- Skip rows without the delimiters in order before asking the lexer.
    let slot := (text.dropWhile (· != '<')).dropWhile (· != ',')
    let mark := fun (s : Substring) => s.dropWhile (fun c => !(c matches ':' | '.' | '+' | '-' | '*' | '/' | '%' | '('))
    unless (mark slot).contains '>' || (mark (text.dropWhile (· != '['))).contains ']' do return counts
    let .ok ts := lexFrame "" r.slice.toString r.number | return counts
    return (Frame.Dimension.uses ts).foldl (fun acc (i,stop) => acc.push (ts.extract i stop)) counts

def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token := Id.run do
  let mut out := #[]
  let mut start := 0
  -- An index in an inline expression uses its lexical values.
  let headerEnd := (Frame.Logical.bodyMarker? ts).getD ts.size
  for (i,stop) in Frame.Dimension.uses ts headerEnd do
    let some value := env.bindings[Frame.Dimension.key (ts.extract i stop)]? | continue
    out := (out ++ ts.extract start i).push {ts[i]! with text := value}
    start := stop
  return if start == 0 then ts else out ++ ts.extract start ts.size

end Vive.Source.Headers
