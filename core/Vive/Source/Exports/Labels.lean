-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files

namespace Vive.Source

/-- Both procedures and tables have callable workers. -/
def FileExports.callableNames (members : FileExports) : Symbols :=
  FileExports.overlay members.procedures members.tables

/-- Index every spelling of the same declaration in deterministic order. -/
def Symbols.labels (symbols : Symbols) : String → List String :=
  let names := symbols.fold (fun index label key =>
    index.alter key (fun labels => some (label :: labels.getD []))) ({} : Std.HashMap String (List String))
  fun key => (names.getD key []).mergeSort

/-- A single physical frame file can skip binding callable headers.
    Its checked declarations already carry their source names. -/
def Files.callableLabels (files : Files) (members : FileExports) : String → List String :=
  if files.frameImports.isEmpty then fun n => [n] else members.callableNames.labels

end Vive.Source
