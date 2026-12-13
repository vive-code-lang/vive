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
  expansion : Option Frame.Expansion := none
  bodyInputs? : Option (Source.FrameInterface × Source.FrameSource) := none

def FramedText.sites (s : FramedText) : Array Frame.RowOrigin :=
  (s.expansion.map (·.sites)).getD #[]

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) (imports : Frame.Tables) : FramedText :=
  let tables := imports.insertMany prepared.scope.tables.toList
  ⟨(prepared.expansion.map (·.source)).getD src, prepared.headers, scope,
    tables.insertMany prepared.privateTables.toList,prepared.expansion,none⟩

end Vive.Surface.Package
