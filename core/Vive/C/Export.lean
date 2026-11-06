-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.TranslationUnit
import Vive.Core.Native.HostABI
import Vive.Core.Foreign.Parameters

namespace Vive.C

/-- C definition and reachable provider declarations from a single checked entry. -/
structure Export where
  symbol : String
  unit : TranslationUnit
  providers : List (String × List Core.Foreign.Param)
  fpEnvironment : Bool
  requiresUnsafe : Bool := false
  header : Option String := none
  rustBinding : Option String := none
  valueSignature : Option Core.Native.HostABI.ValueSignature := none

def Export.code (e : Export) := e.unit.render

inductive Placement where
  | external
  | embedded (inlineRoot : Bool)

end Vive.C
