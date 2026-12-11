-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.AssemblyText
import Vive.Source.Braced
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

namespace Bodies

def isCodeSelection (s : Substring) := (s.dropPrefix? "codes:".toSubstring).isSome

def isHeaderDirective (s : Substring) :=
  LocalNames.starts s || isCodeSelection s || isSignatureDeclaration s || Surface.Frame.ColumnTypes.starts s

abbrev Headers := Std.HashMap Nat Surface.Frame.Logical.Header
abbrev Interfaces := Std.HashMap Nat (Nat × String.Pos × Array Declaration)

inductive Directive where
  | surface (owner : Declaration)
  | instructions (owner : Declaration)
  | arithmetic
  | namespace_
  | places
  | metadata
  | note (following : Nat)
  | interface (until_ : Rows.Cursor) (declarations : Array Declaration)
  | logical (header : Surface.Frame.Logical.Header)
  | fileGroup
  | quotedImport

def directive (headers : Headers) (prepared : Interfaces) (row : Rows.Row) (current : Option Declaration) (surfaceNotes := false) : Option Directive := Id.run do
  let slice := row.slice
  if let some decl := current then
    if decl.procedure.isSome && decl.body.isEmpty && Braced.starts slice && !decl.isTypedAssembly then
      return some (.surface decl)
    if AssemblyText.header slice && decl.words.head? == some "asm" then
      return some (.instructions decl)
  else
    if surfaceNotes then
      if let some count := Surface.Lexer.noteRows? slice then return some (.note count)
    if RowHead.begins slice ["arithmetic"] then return some .arithmetic
    if fileGroupDirective slice then return some .fileGroup
    if (RowHead.after? slice.trimLeft "import").any (·.front == '"') then return some .quotedImport
    if RowHead.begins slice ["import","proc"] then return some .metadata
    if isNamespace slice then return some .namespace_
    if isPlaceDeclaration slice then return some .places
    if isHeaderDirective slice then return some .metadata
  if let some (last,after,ds) := prepared[row.number]? then return some (.interface ⟨after.byteIdx,last⟩ ds)
  if current.isNone && logicalHead slice then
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
