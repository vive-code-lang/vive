-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Transaction.Report

/-!
# Recognizing the transaction runtime operations

Read the checked definitions of polling, submission, reconciliation,
abandonment and retirement from the preprocessed header. The program
records each tested option bit and each receipt literal.
-/
namespace Vive.C.Service.Runtime.Transaction

open Vive.Runtime.Service (RunOptions)

namespace Parser
open Scalar.Header
open Read (skip after)
open Runtime.Parser (functionBody literals literal)

private def bit : Read Input
  | .name "vv_rt_cancel" :: ts => some (.cancel,ts)
  | .name "vv_rt_delivered" :: ts => some (.delivered,ts)
  | .name "vv_rt_ack" :: ts => some (.ack,ts)
  | _ => none

private def body (ls : List String) (method : String) (read : Read α) :=
  functionBody ls ("static bool vv_rt_txn_" ++ method) "void" read

private def globals (ls : List String) : Option Unit := do
  let applied ← ls.find? (·.startsWith "static unsigned vive_txn_applied")
  complete "static unsigned vive_txn_applied;" (← Scalar.Lexer.tokenize applied)
  let receipt ← ls.find? (·.startsWith "static const char *vive_txn_receipt")
  complete "static const char *vive_txn_receipt;" (← Scalar.Lexer.tokenize receipt)

private def submit (ls : List String) : Option (Input × Input × Input) :=
  body ls "submit" do
    let increment ← after "if (" bit
    let first ← after ") ++vive_txn_applied; return" bit
    let second ← after "&&" bit
    skip ";"
    return (increment,first,second)

private def finish (ls : List String) : Option (String × String) :=
  functionBody ls "static void vv_rt_txn_finish" "bool applied" (tokenize := literals) do
    let finished ← after "vive_txn_receipt = applied ?" literal
    let aborted ← after ":" literal
    skip ";"
    return (finished,aborted)

def program (mode : Bool) (ls : List String) : Option Kernel := do
  globals ls
  let veto ← body ls "poll" (after "return !" bit <* skip ";")
  let (increment,first,second) ← submit ls
  body ls "reconcile" (skip "return vive_txn_applied != 0;")
  body ls "abandon" (skip "return true;")
  let (finished,aborted) ← finish ls
  return ⟨veto,increment,first,second,finished,aborted,← reporter mode ls⟩

def read (header : String) (mode : Bool) : Option Kernel := do
  let selected ← Runtime.Parser.active header mode (some "VIVE_NATIVE_TRANSACTION_H")
  let includes := selected.includes.map Prod.fst
  guard (includes.contains "\"runtime.h\"" && (!mode || includes.contains "<stdio.h>"))
  program mode selected.lines
end Parser

structure Certificate (header : String) (mode : Bool) : Type where
  read : Parser.read header mode = some (Kernel.standard mode)

def certify (header : String) (mode : Bool) : Except String (Certificate header mode) :=
  if h : Parser.read header mode = some (Kernel.standard mode) then .ok ⟨h⟩
  else .error "unrecognized native transaction methods or report"

end Vive.C.Service.Runtime.Transaction
