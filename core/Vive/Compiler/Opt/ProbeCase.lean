-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json

namespace Vive.Compiler.Opt
open Lean

/-- Portable probe settings. Host executables and native trust grants remain local. -/
structure ProbeInput where
  inputs : List String := []
  expected : Option Json := none
  disabled : List String := []
  loopProfile : Option String := none
  deriving FromJson, ToJson, BEq

structure ProbeDifference where
  path : List Json
  kind : String
  expected : Json
  actual : Json
  deriving ToJson, FromJson

structure ProbeFailure where
  stage : String
  difference : ProbeDifference
  deriving ToJson, FromJson

structure ProbeCase extends ProbeInput where
  failure : Option ProbeFailure := none
  deriving FromJson, ToJson

end Vive.Compiler.Opt
