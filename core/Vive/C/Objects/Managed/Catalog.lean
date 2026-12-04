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

def declaration (profile : Profile) (text : String) : Option String := do
  let lines := text.splitOn "\n"
  let body ← plain lines.length lines
  Service.Body.Parser.original profile (String.intercalate "\n" body)

def source (u : TranslationUnit) (profile : Profile) : Service.Body.Parser.Selection :=
  ⟨profile.observe,u.declarations.filterMap (declaration profile),u.definitions.filterMap (Service.Body.Parser.original profile)⟩

def parse (u : TranslationUnit) (profile : Profile) : Definitions :=
  Service.Body.Parser.compileWith u (source u profile) (typed := true)

end Vive.C.Objects.Managed
