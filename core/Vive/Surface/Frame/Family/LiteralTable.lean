-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block

/-! A static table preserves literal cells and their order in source and
    archived headers. A selector binds those same cells in every scope. -/
namespace Vive.Surface.Frame.LiteralTable

/-- Read an indented table directly from its module or an isolated
    header. The first ungrouped dedent ends the capture. -/
def readLines (file : Option String) (lines : Array String) (first start : Nat)
    (qualify : String → String) (readRow := DeclarationFamily.readLine Family.tableLine) :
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
    let fields ← readRow path raw (first+i)
    for (site,cells) in fields do
      if !rows.isEmpty && rows[0]!.words.length != cells.size then
        failAt path site "S_SYNTAX"
          s!"expected {rows[0]!.words.length} columns in static table row, found {cells.size}"
      rows := rows.push ⟨site.line,.text cells.toList,file,site.column⟩
  if rows.isEmpty then failAt path name.toSite "S_SYNTAX" "expected rows after static table"
  return {exported,header := ⟨first+start,["static","table",qualify name.text],file,1⟩,body := rows}

def read (file : Option String) (text : String) (first : Nat) (qualify : String → String) :=
  readLines file (Source.Comments.templateRows text) first 0 qualify

def capture (path : String) (lines : Array String) (i : Nat) : Except String Source.Declaration :=
  readLines path lines 1 i id

end Vive.Surface.Frame.LiteralTable
