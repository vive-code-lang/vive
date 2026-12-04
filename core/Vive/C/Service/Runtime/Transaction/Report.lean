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
open Scalar.Header
open Runtime.Parser (definition literal literals)

private def identity (format : String) : Option Nat := do
  let start := "{\"id\":"
  let finish := ",\"action\":\"%s\"}"
  guard (format.startsWith start && format.endsWith finish)
  let field := (format.drop start.length).dropRight finish.length
  let n ← field.toNat?
  guard (toString n == field)
  return n

def reporter (mode : Bool) (ls : List String) : Option (Option Nat) := do
  let name := "static void vive_transaction_report"
  if !mode then
    guard (!(ls.any (·.startsWith name)))
    return none
  let ts ← definition ls name "void" literals
  let (begin_,ts) ← literal (← consume "printf(" ts)
  guard (begin_ == ",\"transaction\":{\"applied\":%u,\"receipts\":[")
  let (mid,ts) ← literal (← consume ",vive_txn_applied); if (vive_txn_receipt) printf(" ts)
  let id_ ← identity mid
  let (end_,ts) ← literal (← consume ",vive_txn_receipt); fputs(" ts)
  guard (end_ == "]}")
  complete ",stdout); }" ts
  return some id_
end Parser

end Vive.C.Service.Runtime.Transaction
