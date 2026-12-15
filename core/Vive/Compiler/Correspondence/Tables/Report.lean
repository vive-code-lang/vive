-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tables.Reader
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.Tables
open JsonOutput

def report (pools : String → Pool) (graph : Core.Checked) (named : Selection.Names) (root : String) : List (String × Value) :=
  match inventory pools graph named with
  | .error e => [("sourceTables",ProofReport.unsupported graph root none e)]
  | .ok list =>
    if list.val.isEmpty then [] else
    let evidence := ProofReport.proved
      ["Vive.Compiler.Correspondence.Tables.Inventory.member",
       "Vive.Compiler.Correspondence.Tables.Certificate.exec_iff",
       "Vive.Compiler.Correspondence.Tables.Certificate.called"]
      ["Each selected literal table agrees with the width and concatenated elements of its retained declaration",
       "A lookup takes two Reference instructions. A valid index returns its element, and an invalid index refuses with the original index. Both preserve memory",
       "Calls passing one in-place word return the same status and word to their caller"]
      ["Captured modules, resolved table names, declaration tokens and primitive literal decoding",
       "A concrete selected table worker with one word argument"]
    let words := (list.val.map (fun t => t.2.checked.lookup.table.words.size)).sum
    [("sourceTables",ProofReport.counted evidence [("tables",encode list.val.length),("words",encode words)])]

end Vive.Compiler.Correspondence.Tables
