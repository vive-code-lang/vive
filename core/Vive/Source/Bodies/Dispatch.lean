-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Source.LocalNames
import Vive.Surface.Frame.ColumnTypes
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Lexer.Lines

/-! Prepared headers and the physical rows that introduce each body.
    Header discovery uses these rules before the body reader runs. -/
namespace Vive.Source

def Declaration.isTypedAssembly (d : Declaration) :=
  d.words.head? == some "asm" && d.procedure.any (·.frame.logical.isSome)

/-- Some prepared method and assembly headers introduce physical instructions. -/
def Declaration.physicalBody (d : Declaration) (row : Rows.Row) :=
  d.isTypedAssembly || (RowHead.begins row.slice ["implements"] && (lineTokens row.slice)[2]? == some "in")

namespace Bodies

def isCodeSelection (s : Substring) := (s.dropPrefix? "codes:".toSubstring).isSome

def isHeaderDirective (s : Substring) :=
  isNamespace s || isNamespaceEnd s || isPlaceDeclaration s || RowHead.begins s ["arithmetic"] ||
    LocalNames.starts s || isCodeSelection s || isSignatureDeclaration s || Surface.Frame.ColumnTypes.starts s

abbrev Headers := Std.HashMap Nat Surface.Frame.Logical.Header
abbrev Interfaces := Std.HashMap Nat (Nat × String.Pos × Array Declaration)

inductive Directive where
  | instructions (owner : Declaration)
  | metadata
  | note (following : Nat)
  | interface (until_ : Rows.Cursor) (declarations : Array Declaration)
  | logical (header : Surface.Frame.Logical.Header)
  | fileGroup
  | moduleHeader

def directive (headers : Headers) (prepared : Interfaces) (row : Rows.Row) (current : Option Declaration) (surfaceNotes := false) : Option Directive := Id.run do
  let slice := row.slice
  if let some decl := current then
    if AssemblyText.header slice && decl.words.head? == some "asm" then
      return some (.instructions decl)
  else
    if surfaceNotes then
      if let some count := Surface.Lexer.noteRows? slice then return some (.note count)
    if fileGroupDirective slice then return some .fileGroup
    if RowHead.begins slice ["module"] then return some .moduleHeader
    if RowHead.begins slice ["import","proc"] then return some .metadata
    if isHeaderDirective slice then return some .metadata
  if let some (last,after,ds) := prepared[row.number]? then return some (.interface ⟨after.byteIdx,last⟩ ds)
  if current.isNone then
    return match headers[row.number]? with
      | some header => some (.logical header)
      | none => none
  return none

/-- Locate a selector before the first row outside the instruction block. -/
def instructionSelector? (header : Rows.Row) : Option Rows.Row :=
  let indent := AssemblyText.width header.slice
  let (_,row) := Rows.seek header.slice.str (fun s =>
    !AssemblyText.inside s indent || Surface.Frame.FamilyDirective.control s.trimLeft) header.after
  row.filter (fun r => AssemblyText.inside r.slice indent)

def selectsInstructions (row : Substring) :=
  AssemblyText.header row && (instructionSelector? ⟨0,row⟩).isSome

def afterNote (r : Rows.Row) (count : Nat) :=
  (Rows.seekBy r.slice.str (fun _ k => if k = 0 then none else some (k-1)) r.after count).1

end Bodies
end Vive.Source
