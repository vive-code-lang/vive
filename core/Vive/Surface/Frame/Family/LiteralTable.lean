-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block

/-! A static table preserves literal cells and their order in source and
    archived headers. A selector binds those same cells in every scope. -/
namespace Vive.Surface.Frame.LiteralTable

/-- A linked column supplies its checked digits or quoted bytes. -/
private def column (codes : Codes) (group : CodeGroup) (name : String) (i : Nat) : Except String String := do
  if let some attrs := group.attributes then
    if (CodeColumns.byteIndex? (← group.columns.get.val) name).isSome then
      return ← CodeColumns.columnToken group attrs (← CodeColumns.readRow attrs name i) name name
  CodeColumns.unsignedCell codes group name i

/-- Read an indented table directly from its module or an isolated
    header. The first ungrouped dedent ends the capture. -/
def readLines (file : Option String) (lines : Array String) (first start : Nat)
    (qualify : String → String) (codes : Codes) (offset := 0) :
    Except String Source.Declaration := do
  let path := file.getD "<source>"
  let (exported,name) ← DeclarationFamily.readLine Family.tableName path lines[start]! (first+start)
  let mut rows : Array Source.Line := #[]
  let mut next := start+1
  for i in [start+1:lines.size] do
    if i < next || !FamilyBody.content lines[i]! then continue
    if Source.Rows.topLevel lines[i]!.toSubstring then break
    let (stop,raw) := FamilyBody.group lines i
    next := stop
    let tokens ← lex path raw (first+i)
    let tokens ← if tokens.any (·.text == "::") then do
      let values ← codes.resolveWith path tokens (some (column codes)) (some (offset+first+start))
      if let some t := values.find? (·.isColumn) then
        failAt path t.toSite "S_SYNTAX" "select a column by member in a named table, as in Book::Member.column"
      pure values
    else pure tokens
    let (fields,_) ← Pass.finish (Family.tableLine <* expect "<eof>") {path,tokens}
    for (site,cells) in fields do
      if !rows.isEmpty && rows[0]!.words.length != cells.size then
        failAt path site "S_SYNTAX"
          s!"expected {rows[0]!.words.length} columns in static table row, found {cells.size}"
      let row : Source.Line := ⟨site.line,.text cells.toList,file,site.column⟩
      checkNamedRow row
      rows := rows.push row
  if rows.isEmpty then failAt path name.toSite "S_SYNTAX" "expected rows after static table"
  return {exported,header := ⟨first+start,["static","table",qualify name.text],file,1⟩,body := rows}

def read (file : Option String) (text : String) (first : Nat) (qualify : String → String) (codes : Codes) :=
  readLines file (Source.Comments.templateRows text) first 0 qualify codes

def capture (path : String) (lines : Array String) (i : Nat) (codes : Codes) (offset : Nat) :=
  readLines path lines 1 i id codes offset

end Vive.Surface.Frame.LiteralTable
