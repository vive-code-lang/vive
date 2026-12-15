-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Instantiation.Names
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Compiler.Coverage.Libraries
open Core ProofReport
open JsonOutput (Value encode)

def operation (rule name : String) (result : Value) :=
  withField (withField result "rule" (encode rule)) "operation" (encode name)

def report (rule name : String) (steps : Nat) (theorems claims assumptions : List String) :=
  operation rule name (counted (proved theorems claims assumptions) [("maxReferenceInstructions",encode steps)])

def executionTheorem := "Vive.Core.Reference.Library.Adapter.Implementation.executes"

def linearBound (rule name : String) (claim : Value) (cost : Reference.Library.Adapter.Cost) (unit : String) :=
  let bound := s!"{cost.fixed} + {cost.rate} per {unit}"
  operation rule name (withField claim "referenceInstructionBound" (encode bound))

/-- Each call proposes a model with its type arguments. Return the first one that
    certifies the whole caller, including its own exits and fuel. -/
def firstCall? (p : Checked) (proc : CheckedProc) (named : InstanceNames.Rows)
    (select : CheckedProc → String → List Ty → Option Value) : Option Value := do
  let mut tried := #[]
  for instr in proc.code do
    let .step (.call symbol types ..) .. := instr | continue
    let call : ProcInstance := ⟨symbol,types⟩
    if tried.contains call then continue
    let some worker := p.findProc? symbol | continue
    let some instance_ := if named.isEmpty then some call else InstanceNames.instanceOf named symbol | continue
    if let some proof := select worker (Identifier.short worker.decl.sourceName) instance_.types then return proof
    tried := tried.push call
  none

def methodReport (text : Reference.Library.Adapter.Raw.Meaning)
    (proof : Reference.Library.Adapter.Implementation spec p proc) (reply : Option String := none) : Value :=
  let claim := proved [executionTheorem]
    (reply.toList ++ [text.success,text.refusal,text.frame])
    [text.input,"Arbitrary allocation policy and memory. Output slots are initially vacant"]
  let cost := proof.cost
  let sized := if cost.rate == 0 then counted claim [("maxReferenceInstructions",encode cost.fixed)]
    else withField claim "referenceInstructionBound" (encode s!"{cost.fixed} + {cost.rate} × ({text.unit})")
  withField sized "model" (encode text.model)

/-- Report only a proof of the selected procedure's whole contract. -/
def method? (p : Checked) (proc : CheckedProc) (method : Reference.Library.Adapter.Raw.Contract) : Option Value := do
  return methodReport method.meaning (← method.read? p proc)

end Vive.Compiler.Coverage.Libraries
