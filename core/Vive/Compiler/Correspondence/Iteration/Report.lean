-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Programs
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Correspondence.Iteration
open JsonOutput (Value encode)

def report {v : Selection.Validation src linked graph named root}
    (cert : Whole.Certificate catalog v) : List (String × Value) :=
  match inventory cert with
  | .error why => [("sourceTraversal",ProofReport.unsupported graph root none why)]
  | .ok table =>
    let sites := table.val.sum
    if sites == 0 then [] else
    let theorems := ["Inventory.member","Covered.schedule","Valid.actual","Valid.returned",
      "Chain.ordered","Chain.exactly","Chain.serial"]
    let claims := [
      "At each recorded range, successful tests enter the body at consecutive indices starting at the evaluated lower bound",
      "Every reached increment advances exactly one index without wrapping. A false test exhausts the half-open interval",
      "An interrupted activation visits a prefix. The ordered commands describe the same Reference effects, including calls and refusal"]
    let assumptions := [
      "Resolved lexical range sites, the operand initializing the counter, the captured upper word and the declared frame arity",
      "An activation is complete at its false guard. This property concerns serial ranges and their body entries"]
    let proof := ProofReport.proved (theorems.map ("Vive.Compiler.Correspondence.Iteration." ++ ·)) claims assumptions
    let count := table.val.countP (· != 0)
    [("sourceTraversal",ProofReport.counted proof [("sites",encode sites),("workers",encode count)])]

end Vive.Compiler.Correspondence.Iteration
