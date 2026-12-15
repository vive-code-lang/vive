-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordSpan.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

def words? (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordSpan.certify? p proc
  let meaning := match c.op with
    | .total => "Returns the mathematical unsigned sum when it fits, or refuses with a vacant result slot if the sum is at least 2^64"
    | .count => "Returns the number of positions equal to the key in the borrowed view"
    | .find => match c.output with
      | .value => "Tag 1 carries the first view-relative matching index. Tag 0 has no payload and means the key is absent"
      | .tagIndex => "Returns (1, first view-relative matching index) on a match or (0, 0) when absent"
  let result := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordSpan.bounded"]
    [meaning,"The view, key and memory are preserved"]
    ["A word span with length < 2^64 and vacant result slots"]
  let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per input word"
  return operation "VC-001" ("words." ++ c.op.name) (withField result "referenceInstructionBound" (encode cost))

end Vive.Compiler.Coverage.Libraries
