-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Correspondence.Equality

namespace Vive.Compiler.Coverage.Libraries
open ProofReport
open JsonOutput (Value encode)

def operation (rule name : String) (result : Value) :=
  withField (withField result "rule" (encode rule)) "operation" (encode name)

def report (rule name : String) (steps : Nat) (theorems claims assumptions : List String) :=
  operation rule name (counted (proved theorems claims assumptions) [("maxReferenceInstructions",encode steps)])

end Vive.Compiler.Coverage.Libraries
