-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.LiteralTable
import Vive.Surface.Frame.Family.Lookup
import Vive.Surface.Frame.Family.Fragment
import Vive.Surface.Frame.VariantCodes
import Vive.Source.Headers.Nominal

namespace Vive.Surface.Frame.CodeProjection
open scoped Vive.Analysis.ResultOrder

/-- Previous output can include expanded family instances. Index only the
    rows emitted since the last projection, and only on demand. -/
structure Prefix where
  stop : Nat := 0
  groups : Codes := {}
  names : TypeNames := {}
  own : Std.HashSet String := {}
  types : ColumnTypes := {}
  region : Source.Rows.Section := .declarations
  typePrefix : String := ""

/-- Derive the vocabulary from the current groups so later declarations
    participate in short-name selection and ambiguity checks. -/
def Prefix.codes (p : Prefix) :=
  let provider? := fun name => if p.own.contains name then some name else p.groups.nominal? name
  Logical.CodeScope.withTypes p.groups {p.names with provider?}

private def selectName (names : TypeNames) (key target : String) :=
  if key != "*" then names.insert key target
  else if names.prefixes.contains target then names
  else {names with prefixes := target :: names.prefixes}

/-- A staged loop can use either spelling of an earlier declaration. -/
def localCode (codes : Codes) (stem name : String) := Id.run do
  if stem.isEmpty then return codes
  let some group := codes.direct[stem ++ name]? | return codes
  return {codes with direct := codes.direct.insert name group}

def Prefix.advance (p : Prefix) (path : String) (rows : Array ExpandedRow) : Except String Prefix := do
  let src := rows.extract p.stop rows.size
  let lines := src.map (·.text)
  let expanded := Expansion.pack src
  let hidden := Source.Comments.hidden expanded.source
  let mut next := p
  for i in [:lines.size] do
    let row := lines[i]!
    if hidden.contains (i+1) then continue
    let (region,header) := next.region.advance row.toSubstring
    next := {next with region}
    if !header then continue
    if let some stem := Source.LocalNames.typeNamespace? row.toSubstring then
      if (Source.LocalNames.owned expanded.source hidden).start == i+1 then
        next := {next with typePrefix := stem,names := selectName next.names "*" stem}
      continue
    if Source.RowHead.begins row.toSubstring ["types"] then
      let aliases ← Source.LocalNames.parse (expanded.locate ⟨i+1,Source.tokens row,some path,1⟩)
      let names := aliases.foldl (fun env a => selectName env a.name a.target) next.names
      next := {next with names}
      continue
    if Source.staticTable row.toSubstring then
      let d ← (LiteralTable.capture path lines i).mapError (expanded.locateError (some path))
      next := {next with groups := next.groups.includeTable {d with header := expanded.locate d.header}}
      continue
    if ColumnTypes.starts row.toSubstring then
      next := {next with types := ← ColumnTypes.read (expanded.locate ⟨i+1,Source.tokens row,some path,1⟩)}
      continue
    if variantHead row.toSubstring then
      let stop := FamilyBody.next lines (fun s => Source.Rows.topLevel s.toSubstring) (i+1)
      let text := String.intercalate "\n" (lines.extract i stop).toList
      let d ← (Source.Headers.indentedProduct path text (i+1) none).mapError (expanded.locateError (some path))
      let name := (TypeNames.declared? d).get!
      let updated := next.groups.includeVariant (expanded.locate d.header) (next.typePrefix ++ ·)
      next := {next with groups := localCode updated next.typePrefix name}
      continue
    unless Source.RowHead.begins row.toSubstring ["codes"] do
      let name := Source.LocalNames.nominal? ⟨i+1,Source.tokens row,some path,1⟩
      let own := name.elim next.own (fun k => next.own.insert (next.typePrefix ++ k))
      next := {next with own}
      continue
    let d := CodeLookup.capture path lines i (Source.tokens row) (Thunk.pure next.types)
    let header := {d.header with content := .text (Source.codeParts d.header.words).1}
    let book ← CodeColumns.qualify {d with header := expanded.locate (Source.LocalNames.nameCodes (next.typePrefix ++ ·) header), body := d.body.map expanded.locate} id
    let (updated,_) ← CodeColumns.declare next.groups book
    next := {next with groups := localCode updated next.typePrefix header.words[1]!}
  return {next with stop := rows.size}

def selectTokens (codes : Codes) (path : String) (ts : Array Token) (env : Substitution.Bindings) :
    Except String Family :=
  FamilyDirective.loop (Thunk.pure (.ok codes)) path (rowTemplate ts) env

def select (codes : Codes) (path : String) (row : ExpandedRow) (env : Substitution.Bindings) :
    Except String Family := do
  selectTokens codes path (← lexFrame path row.text row.origin.number) env

def indent (row : ExpandedRow) := FamilyBody.padding row.text

/-- Split a grouped row after substituting its names and cells. Sorting
    and lookup then see each member with the same authored source line. -/
def members (grouped : Bool) (row : ExpandedRow) : Array ExpandedRow :=
  if !grouped || row.text.toSubstring.trimLeft.front != '(' then #[row] else
    let line : Source.Line := ⟨row.origin.number,Source.tokens row.text,none,1⟩
    ((CodeColumns.groupedRow line).map fun child =>
      {text := "  " ++ String.intercalate " " child.words, origin := {number:=row.origin.number}}).toArray

/-- Catalogs and declaration bodies share a selector. A loop header can
    span multiple physical rows. -/
def keyword? (row : ExpandedRow) : Option String :=
  FamilyDirective.control? row.text.toSubstring.trimLeft

def action (codes : Codes) (path : String) (lines : Array String) (row : ExpandedRow)
    (env : Substitution.Bindings) (previous : Option Bool) : Except String (Option (Nat × FamilyDirective.Action)) := do
  let key := keyword? row
  if key == some "for" then
    let (ts, stop) ← StaticBlock.header path lines (row.origin.number-1)
    let f ← selectTokens codes path ts env
    return some (stop, .rows f none)
  if FamilyDirective.staged key then
    let d ← FamilyDirective.read path row.text row.origin.number env (Thunk.pure (.ok codes)) previous
    return some (row.origin.number, d)
  return none

def emit (grouped : Bool) (codes : Codes) (path : String) (lines : Array String) (env : Substitution.Bindings)
    (margin : Nat) (rows : List ExpandedRow) (out : Array ExpandedRow) (previous : Option Bool := none) :
    Except String (Array ExpandedRow) := do
  let row :: tail := rows | return out
  let site := Site.atPosition row.origin.number (indent row+1)
  unless indent row == margin do failAt path site "S_SYNTAX" "inconsistent code row indentation"
  match ← action codes path lines row env previous with
  | none =>
    let bindRow := fun (r : ExpandedRow) => Substitution.instantiate r.origin r.text margin env "  "
    let bound := bindRow row
    if FamilyFragment.invokes bound then
      let (body,rest) := tail.span (fun r => margin < indent r)
      emit grouped codes path lines env margin rest (out.push bound ++ (body.map bindRow).toArray)
    else emit grouped codes path lines env margin tail (out ++ members grouped bound)
  | some (_, .binding name value) =>
    emit grouped codes path lines (env.insert name value) margin tail out
  | some (stop, .rows f test) =>
    let rest := tail.dropWhile (·.origin.number ≤ stop)
    let (body,next) := rest.span (fun r => margin < indent r)
    let first :: _ := body | failAt path site "S_SYNTAX" "expected an indented code row"
    let out ← f.rows.foldlM (fun acc values =>
      emit grouped codes path lines (env.insertMany (Substitution.columns f.names values)) (indent first) body acc) out
    emit grouped codes path lines env margin next out test
partial_fixpoint

def bodyRows (lines : Array String) (first : Nat) : List ExpandedRow :=
  (lines.toList.zipIdx first).filterMap fun (text,number) =>
    if !FamilyBody.content text then none else some {text,origin:={number}}

/-- Resolve one contribution after substituting its enclosing loop. Project
    the fragment's own loops over its physical rows, reporting a malformed
    body at its authored site. Generated members identify their invocation. -/
def contribution (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (row : ExpandedRow) (body : List ExpandedRow) : Except String (Array ExpandedRow) := do
  let prepared : FamilyPass.Prepared := ⟨families,{},false,(row :: body).toArray,Thunk.pure (.ok codes)⟩
  let some source ← FamilyFragment.finish path prepared | return #[row]
  let lines := (source.source.splitOn "\n").toArray
  let members_ ← (emit grouped codes path lines {} 2 (bodyRows lines 1) #[]).mapError (source.locateError (some path))
  return members_.map fun r => {text:=r.text,origin:={number:=row.origin.number}}

/-- Bind each supplied block to its own invocation after the outer table
    selectors have run. The ordinary fragment expander owns splicing. -/
def contribute (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (rows : List ExpandedRow) (out : Array ExpandedRow) : Except String (Array ExpandedRow) := do
  let row :: rest := rows | return out
  if FamilyFragment.invokes row then
    let (body,next) := rest.span (fun r => indent row < indent r)
    let fresh ← contribution grouped path families codes row body
    contribute grouped path families codes next (out ++ fresh)
  else contribute grouped path families codes rest (out.push row)
partial_fixpoint

def fragments (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (rows : Array ExpandedRow) : Except String (Array ExpandedRow) := do
  unless rows.any FamilyFragment.invokes do return rows
  contribute grouped path families codes rows.toList #[]

/-- Substitute a visible column after loop and fragment expansion. The
    published rows use only ordinary byte literals, including in lookup keys. -/
def splicePieces (codes : Codes) (inside : Bool) : List String → Except String (List String)
  | [] => return []
  | token :: rest => do
    let piece ← if inside then CodeColumns.projectedPiece codes token else pure token
    let active := token == "(" || (inside && token != ")")
    return piece :: (← splicePieces codes active rest)

def spliceRow (codes : Codes) (path : String) (row : ExpandedRow) : Except String ExpandedRow := do
  unless row.text.contains '.' do return row
  let words := Source.tokens row.text
  match splicePieces codes false words with
  | .ok pieces =>
    if pieces == words then return row
    return ⟨"  " ++ String.intercalate " " pieces,{number:=row.origin.number}⟩
  | .error msg => failAt path (Site.atPosition row.origin.number (indent row+1)) "S_SYNTAX" msg

def materialize (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (rows : Array ExpandedRow) : Except String (Array ExpandedRow) := do
  let rows ← fragments grouped path families codes rows
  if grouped then rows.mapM (spliceRow codes path) else return rows

def label (r : ExpandedRow) := (Source.tokens r.text).head!.takeWhile (· != '=')

def byName (rows : Array ExpandedRow) :=
  let keys := rows.toList.map fun r => (label r,r)
  ((keys.mergeSort (·.1 ≤ ·.1)).map Prod.snd).toArray

/-- A bare columns header takes its fields from the following indented
    block. Both spellings produce the same ordered schema and code rows. -/
def collectColumns : List ExpandedRow → List ExpandedRow
  | [] => []
  | schema :: rows =>
    if Source.tokens schema.text != ["columns"] then schema :: rows else
    let child := fun r => indent r > indent schema
    let fields := rows.takeWhile child
    let pieces := fields.flatMap fun r => Source.tokens r.text
    {schema with text := schema.text ++ " " ++ String.intercalate " " pieces} :: rows.dropWhile child

structure Result (pos size : Nat) where
  next : Nat
  progress : pos < next ∧ next ≤ size
  rows : Array ExpandedRow
  books : Prefix

def rawHeader (lines : Array String) (pos : Nat) := (Source.tokens (lines[pos]?.getD "")).drop 1

/-- Token tables use the same indented row producer, then publish
    their header and cells to the existing literal reader. -/
def layoutOf (raw : List String) :=
  if raw.head? == some "table" then some [] else (Source.catalog raw).schema?

def published (raw : List String) :=
  if raw.head? == some "table" then "static" :: raw.dropLast else raw

def expand (path : String) (lines : Array String) (pos : Nat)
    (previous : Array ExpandedRow) (p : Prefix) (families : TemplateScope) : Except String (Result pos lines.size) := do
  let site := Site.atPosition (pos+1) 1
  let raw := rawHeader lines pos
  let layout := layoutOf raw
  let endAt := fun s : String => Source.codeBoundary layout.isSome s.toSubstring
  let stop := FamilyBody.next lines endAt (pos+1)
  let next := if layout.isSome then stop else stop+1
  if h : next ≤ lines.size then
    let header : ExpandedRow := ⟨String.intercalate " " (published raw),{number:=pos+1}⟩
    let rows := bodyRows (lines.extract (pos+1) stop) (pos+2)
    let schema :: rest := collectColumns rows | failAt path site "S_SYNTAX" "expected members after static codes"
    let index ← p.advance path previous
    let fields := index.types.words (layout.getD (Source.tokens schema.text))
    let attributes := fields.head? == some "columns"
    if attributes && !fields.tail.any (·.contains ':') then
      failAt path site "S_SYNTAX" "expected columns after static codes"
    let body := if attributes && layout.isNone then rest else rows
    let sorted := body.head?.any fun row => Source.tokens row.text == ["order","by","name"]
    let grouped := raw.head? != some "table"
    let expanded ← emit grouped index.codes path lines {} (indent schema) (if sorted then body.drop 1 else body) #[]
    let expanded ← materialize grouped path families index.codes expanded
    let entries := if sorted then byName expanded else expanded
    let columns := if attributes then #[schema] else #[]
    let data := if layout.isSome then entries else (columns ++ entries).push ⟨"end",{number:=stop+1}⟩
    let intro_ ← if ((Source.codeParts raw).1.drop 2).contains "lookup" then do
      let src := #[header] ++ data
      let lookup ← (CodeLookup.expand path (src.map (·.text)) 0 (Thunk.pure index.types)).mapError ((Expansion.pack src).locateError (some path))
      pure (lookup.map fun text => {header with text})
      else pure #[header]
    have := FamilyBody.next_ge lines endAt (pos+1)
    have progress : pos < next := by unfold next; split <;> omega
    return ⟨next,⟨progress,h⟩,intro_ ++ data,index⟩
  else failAt path site "S_SYNTAX" "expected end after static codes"

end Vive.Surface.Frame.CodeProjection
