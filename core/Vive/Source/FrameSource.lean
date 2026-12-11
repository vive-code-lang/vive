-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
import Vive.Source.Bodies.Dispatch

namespace Vive.Source

/-- Lexical names available before a file's first header. -/
structure HeaderBindings where
  types : Surface.Frame.TypeNames := {}
  inputs? : Option InputTemplates := none
  deriving Inhabited

instance : Coe Surface.Frame.TypeNames HeaderBindings := ⟨fun types => {types}⟩

/-- The logical declarations and their bodies share an expansion and line
    numbering. Keep their parsed headers until the bodies have been lowered. -/
structure FrameSource where
  localNames : LocalNames.Scope := {}
  expansion : Option Surface.Frame.Expansion := none
  headers : Bodies.Headers := {}
  interfaces : Bodies.Interfaces := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  privateCases : Surface.Frame.Codes := {}
  deriving Inhabited

/-- Only the defining file can name its private cases. Imported interfaces
    and archived module headers expose the public families. -/
def FrameSource.localScope (s : FrameSource) : FrameInterface :=
  if s.privateCases.direct.isEmpty then s.scope
  else {s.scope with codes := s.privateCases.includeDirect s.scope.codes}

end Vive.Source
