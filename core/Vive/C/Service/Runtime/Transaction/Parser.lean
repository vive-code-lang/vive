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
open Scalar (Tokens)
open Scalar.Header
open Runtime.Parser (definition literals literal)

private def bit : Tokens → Option (Input × Tokens)
  | .name "vv_rt_cancel" :: ts => some (.cancel,ts)
  | .name "vv_rt_delivered" :: ts => some (.delivered,ts)
  | .name "vv_rt_ack" :: ts => some (.ack,ts)
  | _ => none

private def body (ls : List String) (method : String) :=
  definition ls ("static bool vive_txn_" ++ method) "void"

private def globals (ls : List String) : Option Unit := do
  let applied ← ls.find? (·.startsWith "static unsigned vive_txn_applied")
  complete "static unsigned vive_txn_applied;" (← Scalar.Lexer.tokenize applied)
  let receipt ← ls.find? (·.startsWith "static const char *vive_txn_receipt")
  complete "static const char *vive_txn_receipt;" (← Scalar.Lexer.tokenize receipt)

private def poll (ls : List String) : Option Input := do
  let (veto,ts) ← bit (← consume "return !" (← body ls "poll"))
  complete "; }" ts
  return veto

private def submit (ls : List String) : Option (Input × Input × Input) := do
  let (increment,ts) ← bit (← consume "if (" (← body ls "submit"))
  let (first,ts) ← bit (← consume ") ++vive_txn_applied; return" ts)
  let (second,ts) ← bit (← consume "&&" ts)
  complete "; }" ts
  return (increment,first,second)

private def finish (ls : List String) : Option (String × String) := do
  let ts ← definition ls "static void vive_txn_finish" "bool applied" literals
  let (finished,ts) ← literal (← consume "vive_txn_receipt = applied ?" ts)
  let (aborted,ts) ← literal (← consume ":" ts)
  complete "; }" ts
  return (finished,aborted)

def program (mode : Bool) (ls : List String) : Option Kernel := do
  globals ls
  let veto ← poll ls
  let (increment,first,second) ← submit ls
  complete "return vive_txn_applied != 0; }" (← body ls "reconcile")
  complete "return true; }" (← body ls "abandon")
  let (finished,aborted) ← finish ls
  return ⟨veto,increment,first,second,finished,aborted,← reporter mode ls⟩

def read (header : String) (mode : Bool) : Option Kernel := do
  let flags := [("VIVE_OBSERVE",if mode then "1" else "0")]
  let settings : C.Preprocessor.Settings := {builtin := fun _ => none}
  let selected ← C.Preprocessor.selectFrom settings flags header
  let expected := ("VIVE_NATIVE_TRANSACTION_H","")::flags
  guard (selected.macros == expected && selected.names == expected.map Prod.fst)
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
