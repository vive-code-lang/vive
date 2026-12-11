-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Frame
import Vive.Source.FileNames
import Vive.Surface.Package.Resolve

namespace Vive.Surface.Package

/-- Keep the expanded headers and lexical names. Imported and private
    table declarations distinguish indexed calls from view loads. -/
structure FramedText where
  text : String
  headers : Std.HashMap Nat Frame.Logical.Header
  names : Source.FileNames
  tables : Frame.Tables
  owner? : Option Names := none
  expansion : Option Frame.Expansion := none
  bodyInputs? : Option (Source.FrameInterface × Source.FrameSource) := none

def FramedText.sites (s : FramedText) : Array Frame.RowOrigin :=
  (s.expansion.map (·.sites)).getD #[]

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) (imports : Frame.Tables) (owner? : Option Names := none) : FramedText :=
  let tables := imports.insertMany prepared.scope.tables.toList
  let types := owner?.elim scope.types fun ctx => scope.types.insertMany ctx.typeNames
  let types := types.insertMany prepared.localNames.types
  ⟨(prepared.expansion.map (·.source)).getD src, prepared.headers, {scope with types},
    tables.insertMany prepared.privateTables.toList,owner?,prepared.expansion,none⟩

end Vive.Surface.Package
