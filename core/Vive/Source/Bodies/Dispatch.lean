-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Source.LocalNames
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Lexer.Lines

/-! Prepared headers and the physical rows that introduce each body.
    Header discovery uses these rules before the body reader runs. -/
namespace Vive.Source

namespace Bodies


def isHeaderDirective (s : Substring) :=
  isNamespace s || isNamespaceEnd s || isPlaceDeclaration s || RowHead.begins s ["arithmetic"] ||
    LocalNames.starts s || isSignatureDeclaration s

abbrev Procedures := Std.HashMap Nat (Line × Procedure)
abbrev Headers := Std.HashMap Nat Surface.Frame.Logical.Header
abbrev Interfaces := Std.HashMap Nat (Nat × String.Pos × Array Declaration)

inductive Directive where
  | instructions (owner : Declaration)
  | metadata
  | interface (until_ : Rows.Cursor) (declarations : Array Declaration)
  | logical (header : Surface.Frame.Logical.Header)
  | fileGroup
  | moduleHeader
  | continued

def directive (headers : Headers) (prepared : Interfaces) (row : Rows.Row) (current : Option Declaration) : Option Directive := Id.run do
  let slice := row.slice
  if let some decl := current then
    if AssemblyText.header slice && decl.words.head? == some "asm" then
      return some (.instructions decl)
  else
    if fileGroupDirective slice then return some .fileGroup
    if RowHead.begins slice ["module"] then return some .moduleHeader
    if RowHead.begins slice ["import","proc"] then return some .metadata
  if let some (last,after,ds) := prepared[row.number]? then return some (.interface ⟨after.byteIdx,last⟩ ds)
  if current.isNone then
    if isHeaderDirective slice then return some .metadata
    if let some header := headers[row.number]? then return some (.logical header)
  if Rows.nesting slice 0 != 0 && slice.trimLeft.front != '|' then return some .continued
  return none

/-- Locate a selector before the first row outside the instruction block. -/
def instructionSelector? (header : Rows.Row) : Option Rows.Row :=
  let indent := AssemblyText.width header.slice
  let find := fun (r : Rows.Row) depth =>
    if depth != 0 then some (Rows.nesting r.slice depth)
    else if !AssemblyText.inside r.slice indent then none
    else match AssemblyText.kind r.slice with
      | .instruction => some 0
      | .call => some (Rows.nesting r.slice 0)
      | .selector => none
  let (_,row) := Rows.seekBy header.slice.str find header.after (Rows.nesting header.slice 0)
  row.filter (fun r => AssemblyText.inside r.slice indent)

def selectsInstructions (row : Substring) :=
  (AssemblyText.header row || RowHead.begins row ["asm"]) && (instructionSelector? ⟨0,row⟩).isSome

end Bodies
end Vive.Source
