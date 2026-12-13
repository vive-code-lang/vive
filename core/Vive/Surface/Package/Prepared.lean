-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Surface.Package.FramedText
import Lean.Data.Json

namespace Vive.Surface.Package

abbrev Templates := List (String × Frame.DeclarationFamily)
abbrev TemplateBindings := List (String × Source.FileExports)

structure Prepared where
  localAliases : Array Source.LocalNames.Alias := #[]
  templates : Templates := []
  templateBindings : TemplateBindings := []
  direct : Std.HashMap String FramedText := {}
  lexical : Std.HashMap String Source.FrameInterface := {}
  scope : Scope := {}
  origins : Std.HashMap String String := {}
  hidden : Std.HashSet String := {}
  signatures : Std.HashMap String Frame.Callable := {}
  logical : Lean.Json := .mkObj []
  uses : List String := []

end Vive.Surface.Package
