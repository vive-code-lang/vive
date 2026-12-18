-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Tokens
import Vive.Surface.Frame.Family.Lookup
import Vive.Surface.Frame.CodeColumns.Cells

namespace Vive.Surface.Frame.FamilyColumns

/-- Projection consumes byte pieces first. Leave the scalar ranges in
    order for the catalog reader, including grouped cells and defaults. -/
private def names (row : ExpandedRow) : Array (Nat × Nat) × Array (String × String × Nat) := Id.run do
  unless row.text.contains ':' || row.text.contains '.' do return (#[],#[])
  let src : Source.Rows.Row := ⟨row.origin.number,row.text.toSubstring⟩
  Source.Rows.foldWords src (Source.tokens row.text) false (#[],#[]) fun (ranges,bytes) _ _ col word => do
    if word.contains '"' then return (ranges,bytes)
    if word.startsWith ".." then
      let some (family,_) := Identifier.qualified (word.drop 2) | return (ranges,bytes)
      return (ranges,bytes.push (word,Source.labelPath family,col+2))
    let mut ranges := ranges
    if word.contains '<' then
      let start := (word.takeWhile (· != '<')).length + 1
      let role := (word.drop start).takeWhile (· != '>')
      ranges := ranges.push (col+start,col+start+role.length)
    let some (offset,family,key) := CodeColumns.operand? word | return (ranges,bytes)
    let start := col + offset
    if (Identifier.qualified key).any (fun (member,field) => !CodeRead.isProperty (member == "*") field) then
      return (ranges,bytes.push (word,Source.labelPath family,start))
    return (ranges.push (start,start+family.length),bytes)

/-- Grouping, sorting and header publication preserve operand
    order but can change all the columns and the diagnostic site. -/
def sources (rows : List ExpandedRow) (owner? : ExpandedRow → Nat → Option ModuleSite) : RowRole :=
  if !rows.any (fun r => r.text.contains ':' || r.text.contains '.') then .source else .columns (Thunk.mk fun _ => Id.run do
    let mut numbers := #[]
    let mut pieces := #[]
    for row in rows do
      let (ranges,bytes) := names row
      for (col,_) in ranges do numbers := numbers.push (owner? row col)
      for (word,book,col) in bytes do pieces := pieces.push (ByteOperand.mk word book (owner? row col))
    return {numbers,pieces})

def single (r : ExpandedRow) :=
  if r.origin.role matches .columns _ then r.origin.role
  else sources [r] fun row col => row.origin.owner? col

def pieces (r : ExpandedRow) (role : RowRole) : List ByteOperand := Id.run do
  if r.origin.file.isNone && !(r.origin.role matches .columns _) then return []
  let .columns sites := role | return []
  return sites.get.pieces.toList

private def issuer (scope : Option ModuleSite) := scope.map fun o => (o.file,o.instance?)

/-- A literal keeps the declaration's origin. Mark catalog names
    supplied by other origins with an index, which cannot be a catalog
    identifier. The ordinary reader distributes these origins through
    grouped fields, member lists and omitted defaults. -/
private def origins (root : Option ModuleSite) (rows : Array ExpandedRow) :
    Array (Option ModuleSite) × Array (Array String) := Id.run do
  let home := issuer root
  let mut scopes := #[]
  let mut lines := #[]
  for row in rows do
    let mut text := ""
    let mut stop := 0
    let recorded := match row.origin.role with | .columns sites => sites.get.numbers | _ => #[]
    let supplied := row.origin.changes.any fun e =>
      e.inserted > 0 && (e.start != 0 || e.inserted > FamilyBody.padding row.text)
    if !recorded.isEmpty || supplied || issuer row.origin.literal? != home then
      let positions := SourcePositions.build row.text
      for ((col,last),i) in (names row).1.zipIdx do
        let owner := (recorded[i]?).getD (row.origin.owner? col)
        if issuer owner == home then continue
        text := text ++ sourceSlice row.text stop (col-1-stop) positions ++ toString scopes.size
        scopes := scopes.push owner
        stop := last-1
    lines := lines.push (if stop == 0 then row.text else text ++ row.text.drop stop)
  if scopes.isEmpty then return (#[],#[])
  let words := Source.catalogWords lines[0]!.toSubstring
  return (scopes,(CodeLookup.capture "" lines 0 words).body.map (·.words.tail.toArray))

/-- An owner can supply an unsigned value. Other cells, member names
    and physical row locations pass through unchanged. -/
def resolve (d : Source.Declaration) (owner? : Nat → Nat → String → Option (Codes × String × Core.IR.WordWidth)) :
    Except String Source.Declaration := do
  let body ← d.body.mapIdxM fun i line => do
    if i == 0 || !line.words.any (·.contains ':') then return line
    let cells ← line.words.mapIdxM fun j raw => do
      if j == 0 then return raw
      let some (codes,field,width) := owner? i (j-1) raw | return raw
      let invalid := fun msg => s!"column '{field}': {msg}"
      let number ← (CodeColumns.resolveNumber codes raw).tryCatch (invalidCodeRow line ∘ invalid)
      (CodeColumns.checkWidth width raw number).tryCatch (invalidCodeRow line ∘ invalid)
      return toString number
    return {line with content := .text cells}
  return {d with body}

/-- Capture lexical selections while the physical rows still have
    per-token origins. Leave the family expansion itself intact. -/
def bind (s : Codes) (d : Source.Declaration) (rows : Array ExpandedRow) (offset := 0) :
    Except String Source.Declaration := do
  let root := rows[0]?.bind (·.origin.literal?)
  let (scopes,cells) := origins root rows
  let d ← CodeColumns.qualify d id
  let fields ← CodeColumns.columns d id
  let columns := (cells[0]?.getD #[]).map fun field => do
    let some (_,some role) := Text.splitField? field '<' | none
    (role.dropRight 1).toNat?
  let before := some (offset + d.header.number)
  let home := s.labelReader root before
  let readers := scopes.map fun site => s.labelReader site before
  let projected := !rows.isEmpty || s.issued.get.codes.contains d.header.words[1]!
  resolve d fun i j raw => do
    let column ← fields[j]?
    let .unsigned width := column.encoding | none
    guard (raw.contains ':' && !Core.ByteLiterals.packed raw)
    let name := Source.labelPath (raw.takeWhile (· != ':'))
    let index? := columns[j]?.join <|> do
      let token ← (← cells[i]?)[j]?
      let (family,_) ← Source.memberParts? token
      family.toNat?
    let select := (index?.bind (readers[·]?)).getD home
    -- A caller or sibling uses the instantiating catalog. Freeze a visible
    -- value before a loop reads this row in the template's defining file.
    let codes ← select name <|> do
      guard (projected && (s.group? name).isSome)
      return s
    return (codes,column.field,width)

def generated (codes : Codes) (site? : Nat → Option RowOrigin) (d : Source.Declaration) :=
  (site? d.header.number).any fun o =>
    (CodeColumns.schema? d).isSome && ((o.file.bind codes.declaration?).isSome ||
      d.body.any fun line => (site? line.number).any (fun s => s.role matches .columns _))

def read (s : Codes) (sites : Array RowOrigin) (r : Source.Rows.Row) (stop : Source.Rows.Cursor)
    (d : Source.Declaration) : Except String Source.Declaration := do
  unless generated s (fun n => sites[n-1]?) d do
    if (CodeColumns.schema? d).isNone || s.issued.get.codes.isEmpty then return d
    return ← bind s d #[]
  let text := r.slice.str.extract r.slice.startPos ⟨stop.byte⟩
  let rows := (Source.Rows.fields text).mapIdx fun i row => ExpandedRow.mk row (sites[r.number-1+i]?.getD {number := i+1})
  bind s d rows

end Vive.Surface.Frame.FamilyColumns
