-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.C.TranslationUnit
import Vive.Core.Native.HostABI
import Vive.Core.Foreign.Parameters

namespace Vive.C

/-- A source instance contributing to this translation unit. A symbol and
    declaration identify its local C entry when it survives lowering. -/
structure Worker where
  source : String
  location : String
  procedure : String
  «instance» : String
  symbol : Option String
  declaration : Option String
  provider : Option String
  deriving Lean.ToJson

/-- C definition and reachable provider declarations from a single checked entry. -/
structure Export extends Core.Native.HostABI.Interface where
  symbol : String
  workers : List Worker
  unit : TranslationUnit
  providers : List (String × Core.Native.Provider)
  providerObjects : List String := []
  fpEnvironment : Bool
  runtime : Bool
  /-- A grouped unit needs IEEE runtime declarations independently of entry admission. -/
  usesIeeeRuntime : Bool := false
  requiresUnsafe : Bool := false

def Export.interfaceHeader (e : Export) : String :=
  let key := "VV_ABI_HEADER_" ++ e.symbol
  s!"#ifndef {key}\n#define {key}\n" ++ e.publicHeader ++
    String.join (e.providerObjects.map (· ++ "\n")) ++ Core.Native.providerDeclarations e.providers ++ "#endif\n"

def Export.code (e : Export) := e.unit.render

inductive Placement where
  | external
  | embedded (inlineRoot : Bool)

end Vive.C
