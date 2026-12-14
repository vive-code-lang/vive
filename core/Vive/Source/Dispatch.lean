-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import Vive.Source.Clauses

namespace Vive.Source

/-- Indexed calls name the locations to transfer, with two caller
    continuations and an optional separate invalid-index label.
    Indexed tail calls forward the current frame and both results. -/
inductive Dispatch.Transfer where
  | call (args : List String) (yes no : String) (invalid : Option String)
  | tail (invalid : String)

def Dispatch.Transfer.binding : Transfer → Call
  | .call args .. => Call.parse (Call.given args)
  | .tail .. => Call.parse []

def Dispatch.Transfer.isTail : Transfer → Bool
  | .call .. => false
  | .tail .. => true

structure Dispatch where
  tag : String
  first : String
  rest : List String
  transfer : Dispatch.Transfer

def Dispatch.targets (d : Dispatch) := d.first :: d.rest

def Dispatch.ofTargets (tag : String) (targets : List String) (transfer : Transfer) : Except String Dispatch := do
  let first :: rest := targets | throw "dispatch needs at least one target"
  return ⟨tag,first,rest,transfer⟩

def Dispatch.parse? : List String → Except String (Option Dispatch)
  | "dispatch" :: tag :: "in" :: words => do
    let (targets,rest) ← splitClause "with" words
    let (args,edges) ← splitClause "->" rest
    let transfer ← match edges with
      | [yes,no] => pure (Transfer.call args yes no none)
      | [yes,no,bad] => pure (Transfer.call args yes no (some bad))
      | _ => throw "invalid dispatch continuations"
    return some (← ofTargets tag targets transfer)
  | "taildispatch" :: tag :: "in" :: words => do
    let (targets,edges) ← splitClause "->" words
    let [bad] := edges | throw "invalid dispatch continuations"
    return some (← ofTargets tag targets (.tail bad))
  | _ => pure none

end Vive.Source
