-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Transaction.Syntax
import Vive.C.Service.Runtime.Parser.Literals

/-!
# Parsing the transaction report formatter

Read the active header's printf and fputs sequence, including
the ID in its literal receipt format. The argument positions
identify the unsigned counter and the receipt pointer.
-/
namespace Vive.C.Service.Runtime.Transaction

open Vive.Runtime.Service (RunOptions)

namespace Parser
open Read (skip after)
open Runtime.Parser (functionBody literal literals)

private def identity (format : String) : Option Nat := do
  let start := "{\"id\":"
  let finish := ",\"action\":\"%s\"}"
  guard (format.startsWith start && format.endsWith finish)
  let field := (format.drop start.length).dropRight finish.length
  let n ← field.toNat?
  guard (toString n == field)
  return n

def reporter (mode : Bool) (ls : List String) : Option (Option Nat) := do
  let name := "static void vv_rt_transaction_report"
  if !mode then
    guard (!(ls.any (·.startsWith name)))
    return none
  functionBody ls name "void" (tokenize := literals) do
    let begin_ ← after "printf(" literal
    guard (begin_ == ",\"transaction\":{\"applied\":%u,\"receipts\":[")
    let mid ← after ",vive_txn_applied); if (vive_txn_receipt) printf(" literal
    let some id_ := identity mid | failure
    let end_ ← after ",vive_txn_receipt); fputs(" literal
    guard (end_ == "]}")
    skip ",stdout);"
    return some id_
end Parser

end Vive.C.Service.Runtime.Transaction
