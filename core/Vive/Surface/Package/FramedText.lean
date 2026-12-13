-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameSource
import Vive.Source.FileNames

namespace Vive.Surface.Package

/-- Keep the expanded headers and lexical names. Imported and private
    table declarations distinguish indexed calls from view loads. -/
structure FramedText where
  text : String
  headers : Std.HashMap Nat Frame.Logical.Header
  names : Source.FileNames
  tables : Frame.Tables
  /-- Original sites index the captured lexical scopes even when a package
      labels the corresponding diagnostic sites in the expansion. -/
  sites : Array Frame.RowOrigin
  expansion : Option Frame.Expansion := none
  origin : String → String := id
  bodyInputs? : Option (Source.FrameInterface × Source.FrameSource) := none

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) (imports : Frame.Tables) : FramedText :=
  let tables := imports.insertMany prepared.scope.tables.toList
  {text := (prepared.expansion.map (·.source)).getD src, headers := prepared.headers, names := scope,
   tables := tables.insertMany prepared.privateTables.toList, expansion := prepared.expansion,
   sites := (prepared.expansion.map (·.sites)).getD #[]}

end Vive.Surface.Package
