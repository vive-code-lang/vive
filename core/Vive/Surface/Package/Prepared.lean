-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Core
import Vive.Surface.Package.Files
import Vive.Surface.Package.FramedText

/-! The source inventory shared by package loading and lexical replay. -/
namespace Vive.Surface.Package
open Lean

abbrev Templates := List (String × Frame.DeclarationFamily)

structure Prepared where
  localAliases : Array Source.LocalNames.Alias := #[]
  templates : Templates := []
  direct : Std.HashMap String FramedText := {}
  lexical : Std.HashMap String Source.FrameInterface := {}
  index? : Option SourceIndex := none
  scope : Scope := {}
  infos : Array SourceInfo := #[]
  coreText : Array (String × String) := #[]
  frames : Std.HashMap String Frame.Pending := {}
  signatures : Std.HashMap String Frame.Callable := {}
  privateNames : Std.HashMap String (Std.HashMap String String) := {}
  compiled : Std.HashMap String Source.Module := {}
  logical : Json := Json.mkObj []
  uses : List String := []
  rules : List Vive.Compiler.Package.CallContract := []
  paths : Array String := #[]

end Vive.Surface.Package
