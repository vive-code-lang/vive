-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.UTF8.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

def utf8? (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in UTF8.Operation.all do
    if let some c := UTF8.certify? p proc q then
      let failure := " Step 0 denotes truncation and 1..3 identify the first malformed header or continuation"
      let meaning := match q with
        | .valid => "Returns true exactly when the entire selected view encodes Unicode scalars in their shortest forms"
        | .validate => "Returns Ok(length) or Err(prefix, step) after the longest prefix of whole scalars." ++ failure
        | .tagged => "Tag 0 carries the full length. Tag 1 carries the longest valid prefix and a step." ++ failure
        | .scan => "Succeeds with the full length or refuses with the longest valid prefix and a step." ++ failure
      let ns := "Vive.Core.Reference.Library.UTF8."
      let result := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        ns ++ "exact_scan",ns ++ "scalar_iff",ns ++ "cause"]
        [meaning,"Byte counts are relative to the selected view. The descriptor and all memory are preserved"]
        ["An empty or backed byte view with length < 2^64 and vacant result slots"]
      let cost := s!"{c.worker.cost.fixed} + {c.worker.cost.rate} per input byte"
      return operation "VC-001" ("utf8." ++ q.name) (withField result "referenceInstructionBound" (encode cost))
  none

end Vive.Compiler.Coverage.Libraries
