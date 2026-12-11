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

/-- Each pair brackets one symbolic count, excluding the closing bracket. -/
def dimensionUses (ts : Array Token) (suffixEnd := ts.size) : Array (Nat × Nat) := Id.run do
  let mut arrays := []
  let mut uses := #[]
  for i in [:ts.size] do
    match ts[i]!.text with
    | "<" => arrays := (ts[i-1]!.text == "array") :: arrays
    | ">" => arrays := arrays.drop 1
    | ">>" => arrays := arrays.drop 2
    | "," | "[" =>
      let suffix := ts[i]!.text == "["
      if (if suffix then i >= suffixEnd else arrays.head? != some true) then continue
      if let some stop := Frame.Dimension.stop? ts (i+1) suffix then
        uses := uses.push (i+1,stop)
    | _ => pure ()
  return uses

/-- Indexed headers keep their physical source interval even when
    a catalog supplies its first row of fields on the header. -/
structure HeaderRow extends Row where
  within : slice.startPos.byteIdx ≤ slice.str.utf8ByteSize
  ends : slice.stopPos.byteIdx = lineEnd slice.str slice.startPos.byteIdx
  owned : LocalNames.OwnedTypes := {}

def HeaderRow.qualify (r : HeaderRow) := r.owned.name r.number

instance : Inhabited HeaderRow := ⟨⟨Cursor.row {} "",Nat.le_refl _,rfl,{}⟩⟩

structure Dimensions where
  owned : LocalNames.OwnedTypes := {}
  counts : Array (Array Token) := #[]
  localCases : Array HeaderRow := #[]
  groups : Array HeaderRow := #[]
  generates : Bool := false
  types : Frame.TypeNames := {}

/-- Pass the comment mask into the scan so compiled readers share its thunk across rows. -/
private def scan (src : String) (requests : Bool)
    (expanded : Option (Unit → Option Dimensions) := none)
    (hidden := Thunk.mk fun _ => Comments.hidden src) : Dimensions := Id.run do
  let mut replacement := expanded
  let mut selects := false
  let mut info : Dimensions := {}
  let mut cursor : Cursor := {}
  let mut section_ := Rows.Section.declarations
  while live : cursor.byte < src.utf8ByteSize do
    let r : HeaderRow := ⟨cursor.row src,Nat.le_of_lt live,rfl,{}⟩
    cursor := r.toRow.after
    let (next,header) := section_.advance r.slice
    let owner := header && (LocalNames.typeNamespace? r.slice).isSome
    let group := header &&
      (RowHead.begins r.slice ["codes"] || staticTable r.slice || staticCodes r.slice || Frame.ColumnTypes.starts r.slice)
    let variant := header && Frame.variantHead r.slice
    let generates := !requests && !info.generates && header &&
      (Frame.FamilyDirective.applies r.slice || Frame.FamilyDirective.selection r.slice)
    -- Compute the file-wide comment mask only if this row can change the index or section.
    if (next != section_ || owner || group || variant || generates) && !hidden.get.contains r.number then
      section_ := next
      if generates then info := {info with generates := true}
      if owner then info := {info with owned := LocalNames.owned src hidden.get}
      if group then info := {info with groups := info.groups.push r}
      if variant then
        if RowHead.begins r.slice ["private"] then info := {info with localCases := info.localCases.push r}
        else info := {info with groups := info.groups.push r}
    if !requests then continue
    if header && !selects then selects := owner || RowHead.begins r.slice ["types"]
    if let some read := replacement then
      if Frame.FamilyDirective.applies r.slice ||
          Frame.FamilyDirective.selection r.slice || Frame.FamilyDirective.invokes r.slice then
        if let some dims := read () then return dims
        replacement := none
    let text := r.slice.dropWhile fun c => c != '<' && c != '['
    if text.isEmpty then continue
    -- Skip rows without the delimiters in order before asking the lexer.
    let slot := (text.dropWhile (· != '<')).dropWhile (· != ',')
    let mark := fun (s : Substring) => s.dropWhile (fun c => !(c matches ':' | '.' | '+' | '-' | '*' | '/' | '%' | '('))
    unless (mark slot).contains '>' || (mark (text.dropWhile (· != '['))).contains ']' do continue
    let .ok ts := lexFrame "" r.slice.toString r.number | continue
    for (i,stop) in dimensionUses ts do
      info := {info with counts := info.counts.push (ts.extract i stop)}
  if selects && !info.counts.isEmpty then
    if let .ok scope := LocalNames.read none src hidden.get {} then info := {info with types := scope.types}
  if info.owned.start == 0 then return info
  let attach := fun (r : HeaderRow) => {r with owned := info.owned}
  return {info with groups := info.groups.map attach, localCases := info.localCases.map attach}

/-- Once a directive selects the expanded source, its rows replace the entire input. -/
def dimensions (src : String) (expanded : Unit → Option String) :=
  scan src true (some fun _ => (expanded ()).map (fun text => scan text true))

def declarations (src : String) := scan src false

def groups (src : String) := (declarations src).groups

def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token := Id.run do
  let mut out := #[]
  let mut start := 0
  -- An index in an inline expression uses its lexical values.
  let headerEnd := (Frame.Logical.bodyMarker? ts (results := true)).getD ts.size
  for (i,stop) in dimensionUses ts headerEnd do
    let some value := env.bindings[Frame.Dimension.key (ts.extract i stop)]? | continue
    out := (out ++ ts.extract start i).push {ts[i]! with text := value}
    start := stop
  return if start == 0 then ts else out ++ ts.extract start ts.size

end Vive.Source.Headers
