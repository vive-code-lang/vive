-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordSpan.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

def words? (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordSpan.Operation.all do
    if let some c := WordSpan.certify? p proc q then
      let meaning := match q with
        | .total => "Returns the mathematical unsigned sum when it fits, or refuses with a vacant result slot if the sum is at least 2^64"
        | .count => "Returns the number of positions equal to the key in the borrowed view"
        | .find => "Returns Found with the first view-relative matching index or Missing when absent"
      let result := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordSpan.bounded"]
        [meaning,"The view, key and memory are preserved"]
        ["A word span with length < 2^64 and vacant result slots"]
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per input word"
      return operation "VC-001" ("words." ++ q.name) (withField result "referenceInstructionBound" (encode cost))
  none

end Vive.Compiler.Coverage.Libraries
