-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.TranslationUnit
import Vive.Values.Native.HostABI
import Vive.Values.Foreign.Parameters

namespace Vive.C

/-- C definition and reachable provider declarations from a single checked entry. -/
structure Export where
  symbol : String
  unit : TranslationUnit
  providers : List (String × List Values.Foreign.Param)
  fpEnvironment : Bool
  header : Option String := none
  valueSignature : Option Values.Native.HostABI.ValueSignature := none

def Export.code (e : Export) := e.unit.render

inductive Placement where
  | external
  | embedded (inlineRoot : Bool)

end Vive.C
