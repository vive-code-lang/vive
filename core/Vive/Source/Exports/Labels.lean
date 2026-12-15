-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Identifier.Qualified

namespace Vive.Source

/-- Both procedures and tables have callable workers. -/
def FileExports.callableNames (members : FileExports) : Symbols :=
  FileExports.overlay members.procedures members.tables

abbrev LabelIndex := Std.HashMap String (List String)

/-- Build the reverse index once, before looking up individual workers. -/
def Symbols.labels (symbols : Symbols) : LabelIndex :=
  symbols.fold (fun index label key =>
    index.alter key (fun labels => some (label :: labels.getD []))) {}

def LabelIndex.spellings (index : LabelIndex) (key : String) : List String :=
  (index.getD key []).mergeSort

/-- Fields inherit each public name of their physical table. -/
def LabelIndex.columnNames (index : LabelIndex) (worker : String) : List String :=
  match Identifier.qualified worker with
  | none => []
  | some (owner,field) => (index.getD owner []).map (· ++ "::" ++ field)

/-- A single physical frame file can skip binding callable headers.
    Its checked declarations already carry their source names. -/
def Files.callableLabels (files : Files) (members : FileExports) : Option LabelIndex :=
  if files.frameImports.isEmpty then none else some members.callableNames.labels

end Vive.Source
