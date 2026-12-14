-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameSource
import Vive.Source.FileNames

namespace Vive.Surface.Package

/-- Preserve the expanded headers and the names used by their bodies. -/
structure FramedText where
  text : String
  headers : Std.HashMap Nat Frame.Logical.Header
  names : Source.FileNames
  /-- Original sites index the captured lexical scopes even when a package
      labels the corresponding diagnostic sites in the expansion. -/
  sites : Array Frame.RowOrigin
  expansion : Option Frame.Expansion := none
  origin : String → String := id
  /-- The module that can call its private interface across source files. -/
  owner? : Option String := none
  bodyInputs? : Option (Source.FrameInterface × Source.FrameSource) := none

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) : FramedText :=
  {text := (prepared.expansion.map (·.source)).getD src, headers := prepared.headers, names := scope,
   expansion := prepared.expansion, sites := (prepared.expansion.map (·.sites)).getD #[]}

end Vive.Surface.Package
