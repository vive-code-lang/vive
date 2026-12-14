-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Family.Lookup
import Vive.Surface.Frame.CodeColumns.Cells

namespace Vive.Surface.Frame.FamilyColumns

structure Scope where
  codes : Codes := {}
  sibling? : String → Option (String × Nat) := fun _ => none

/-- Arguments and siblings belong to the instantiating file. A literal
    in an imported family can use only its author's selections. -/
def Scope.reader (s : Scope) (site : Option ModuleSite) : String → Option Codes :=
  match site with
  | none => fun _ => none
  | some owner =>
    let codes := (s.codes.declaration? owner.file).map s.codes.inDefinition
    let instance? := owner.instance?.map (owner.file,·)
    fun name => if instance?.isSome && s.sibling? name == instance? then none else codes

/-- Projection consumes byte pieces first. Leave the scalar ranges in
    order for the catalog reader, including grouped cells and defaults. -/
private def names (row : ExpandedRow) : Except String (Array (Nat × Nat) × Array (String × String × Nat)) := do
  unless row.text.contains ':' || row.text.contains '.' do return (#[],#[])
  let ts ← lex (row.origin.file.getD "") row.text row.origin.number
  let mut out := #[]
  let mut bytes := #[]
  for i in [:ts.size] do
    if i > 0 && [".","::"].contains ts[i-1]!.text then continue
    let (name,n) := Logical.signatureAt ts i
    if i > 0 && ts[i-1]!.text == ".." && ts[i-1]!.endColumn == name.column then
      if let some (family,_) := Identifier.qualified name.text then
        bytes := bytes.push (".." ++ name.text,family,name.column)
      continue
    let annotation := i >= 3 && ts[i-1]!.text == "<" && ts[i-3]!.text == ":"
    let j := i+n+1
    unless annotation || ts[j]?.any (·.text == "::") do continue
    if !annotation && ts[j+2]?.any (·.text == ".") && ts[j+3]?.any (·.text != "mask") then
      let word := name.text ++ "::" ++ ts[j+1]!.text ++ "." ++ ts[j+3]!.text
      bytes := bytes.push (word,name.text,name.column)
      continue
    out := out.push (ts[i]!.column,ts[j-1]!.endColumn)
  return (out,bytes)

/-- Grouping, sorting and header publication preserve operand
    order but can change all the columns and the diagnostic site. -/
def sources (rows : List ExpandedRow) (owner? : ExpandedRow → Nat → Option ModuleSite) : RowRole :=
  if !rows.any (fun r => r.text.contains ':' || r.text.contains '.') then .source else .columns (Thunk.mk fun _ => do
    let mut numbers := #[]
    let mut pieces := #[]
    for row in rows do
      let (ranges,bytes) ← names row
      for (col,_) in ranges do numbers := numbers.push (owner? row col)
      for (word,book,col) in bytes do pieces := pieces.push (ByteOperand.mk word book (owner? row col))
    return {numbers,pieces})

def single (r : ExpandedRow) :=
  if r.origin.role matches .columns _ then r.origin.role
  else sources [r] fun row col => row.origin.owner? col

def pieces (r : ExpandedRow) (role : RowRole) : Except String (List ByteOperand) := do
  if r.origin.file.isNone && !(r.origin.role matches .columns _) then return []
  let .columns sites := role | return []
  return (← sites.get).pieces.toList

private def issuer (scope : Option ModuleSite) := scope.map fun o => (o.file,o.instance?)

/-- A literal keeps the declaration's origin. Mark catalog names
    supplied by other origins with an index, which cannot be a catalog
    identifier. The ordinary reader distributes these origins through
    grouped fields, member lists and omitted defaults. -/
private def origins (root : Option ModuleSite) (rows : Array ExpandedRow) :
    Except String (Array (Option ModuleSite) × Array Source.Line) := do
  let mut scopes := #[]
  let mut lines := #[]
  for row in rows do
    let mut text := ""
    let mut stop := 0
    let recorded ← match row.origin.role with
      | .columns sites => sites.get.map (·.numbers)
      | _ => pure #[]
    let supplied := row.origin.changes.any fun e =>
      e.inserted > 0 && (e.start != 0 || e.inserted > FamilyBody.padding row.text)
    if !recorded.isEmpty || supplied || issuer row.origin.literal? != issuer root then
      for ((col,last),i) in (← names row).1.zipIdx do
        let owner := (recorded[i]?).getD (row.origin.owner? col)
        if issuer owner == issuer root then continue
        text := text ++ (row.text.drop stop).take (col-1-stop) ++ toString scopes.size
        scopes := scopes.push owner
        stop := last-1
    lines := lines.push (if stop == 0 then row.text else text ++ row.text.drop stop)
  if scopes.isEmpty then return (#[],#[])
  let words := Source.catalogWords lines[0]!.toSubstring
  return (scopes,(CodeLookup.capture "" lines 0 words).body)

/-- An owner can supply an unsigned value. Other cells, member names
    and physical row locations pass through unchanged. -/
def resolve (d : Source.Declaration) (owner? : Nat → Nat → String → Option Codes) :
    Except String Source.Declaration := do
  let mut body := #[]
  for (line,i) in d.body.zipIdx do
    let values ← line.words.zipIdx.mapM fun (raw,j) => do
      if i == 0 || j == 0 then return raw
      let some codes := owner? i (j-1) raw | return raw
      let n ← (CodeColumns.resolveNumber codes raw).mapError (line.location ++ ": " ++ ·)
      return toString n
    body := body.push {line with content := .text values}
  return {d with body}

/-- Capture lexical selections while the physical rows still have
    per-token origins. Leave the family expansion itself intact. -/
def bind (s : Scope) (d : Source.Declaration) (rows : Array ExpandedRow) :
    Except String Source.Declaration := do
  let root := rows[0]!.origin.literal?
  let (scopes,cells) ← origins root rows
  let d ← CodeColumns.qualify d id
  let fields ← CodeColumns.columns d id
  let columns := ((cells[0]?.map Source.Line.words).getD []).tail.toArray.map fun field => do
    let [_,role] := field.splitOn "<" | none
    (role.dropRight 1).toNat?
  let home := s.reader root
  let readers := scopes.map s.reader
  resolve d fun i j raw => do
    let .unsigned _ := (← fields[j]?).encoding | none
    guard (raw.contains ':')
    let name := raw.takeWhile (· != ':')
    let index? := columns[j]?.join <|> do
      let token ← (← cells[i]?).words[j+1]?
      let [family,_] := token.splitOn "::" | none
      family.toNat?
    let select := (index?.bind (readers[·]?)).getD home
    select name

def generated (codes : Codes) (site? : Nat → Option RowOrigin) (d : Source.Declaration) :=
  (site? d.header.number).any fun o =>
    (CodeColumns.schema? d).isSome && ((o.file.bind codes.declaration?).isSome ||
      d.body.any fun line => (site? line.number).any (fun s => s.role matches .columns _))

def read (s : Scope) (sites : Array RowOrigin) (r : Source.Rows.Row) (stop : Source.Rows.Cursor)
    (d : Source.Declaration) : Except String Source.Declaration := do
  unless generated s.codes (fun n => sites[n-1]?) d do return d
  let text := r.slice.str.extract r.slice.startPos ⟨stop.byte⟩
  let rows := (text.splitOn "\n").toArray.mapIdx fun i row => ExpandedRow.mk row (sites[r.number-1+i]?.getD {number := i+1})
  bind s d rows

end Vive.Surface.Frame.FamilyColumns
