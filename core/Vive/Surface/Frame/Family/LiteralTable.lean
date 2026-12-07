-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block
import Vive.Surface.Frame.Family.Named

/-! A static table owns literal rows shared by declaration and statement
    selectors. Its archived header carries spellings, including symbolic
    operands resolved independently at each use. -/
namespace Vive.Surface.Frame.LiteralTable

def readLines (file : Option String) (lines : Array String) (first : Nat) : Except String Source.Declaration := do
  let path := file.getD "<source>"
  let name ← DeclarationFamily.readLine Family.tableName path lines[0]! first
  let mut rows : Array Source.Line := #[]
  for i in [1:lines.size] do
    let raw := lines[i]!
    unless FamilyBody.content raw do continue
    let number := first+i
    let fields ← DeclarationFamily.readLine Family.tableLine path raw number
    for (column,cells) in fields do
      if !rows.isEmpty && rows[0]!.words.length != cells.size then
        failAt path (Site.atPosition number column) "S_SYNTAX"
          s!"expected {rows[0]!.words.length} columns in static table row, found {cells.size}"
      rows := rows.push ⟨number,.text cells.toList,file,column⟩
  if rows.isEmpty then failAt path name.toSite "S_SYNTAX" "expected rows after static table"
  return {header := ⟨first,["static","table",name.text],file,1⟩,body := rows}

def read (file : Option String) (text : String) (first : Nat) :=
  readLines file (Source.Comments.templateRows text).1 first

def capture (path : String) (lines : Array String) (i : Nat) : Except String Source.Declaration :=
  let stop := FamilyBody.next lines (fun row => Source.Rows.topLevel row.toSubstring) (i+1)
  readLines path (lines.extract i stop) (i+1)

end Vive.Surface.Frame.LiteralTable
