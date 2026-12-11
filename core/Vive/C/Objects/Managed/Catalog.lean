-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser
import Vive.C.Storage.Arrays
import Vive.C.Objects.Headers

namespace Vive.C.Objects.Managed
open Service.Body (Definitions)
open Service (Profile)

/-- Recover the actual typedef lines of each guarded object. The
    C declarations parser checks the guards and layout assertions.
    Other lines pass to the ordinary C profile preprocessor. -/
private def plain : Nat → List String → Option (List String)
  | _,[] => some []
  | 0,_ => none
  | n+1,lines@(x::tail) => do
    if let some (g,rest) := Declarations.group lines then
      guard (Declarations.read g).isSome
      return g.typedef ++ (← plain n rest)
    return x :: (← plain n tail)

private def unguard (text : String) : Option String := do
  let lines := text.splitOn "\n"
  let body ← plain lines.length lines
  return String.intercalate "\n" body

/-- Replace guarded object declarations with their checked typedefs.
    Leave the complete worker definitions for profile selection. -/
def unguarded (u : TranslationUnit) : TranslationUnit :=
  {u with declarations := u.declarations.filterMap unguard}

def source (u : TranslationUnit) (profile : Profile) : Service.Body.Parser.Selection :=
  Service.Body.Parser.select (unguarded u) profile

def parse (u : TranslationUnit) (profile : Profile) : Definitions :=
  Service.Body.Parser.compileWith u (source u profile) (typed := true)

end Vive.C.Objects.Managed
