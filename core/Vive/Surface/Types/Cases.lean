-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface

/-- A Boolean selects cases by its word value. Matching it does not
    introduce an outcome constructor, payload or extra tag lane. -/
def TypeEnv.matchCases (env : TypeEnv) (ty : Ty) : Array (String × Array Ty) :=
  if ty == .named "Bool" then #[("false",#[]),("true",#[])] else env.alternatives ty

/-- A conditional establishes the scrutinee type before either arm is checked. -/
def conditionType? (head : Token) : Option Ty :=
  if head.text == "if" then some (.named "Bool") else none

end Vive.Surface
