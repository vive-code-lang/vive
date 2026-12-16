-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Syntax
import Vive.C.Mapped.Worker.Parser.Declarations

/-! Shared pieces of the service statement grammar. Indices of
pointer and value operands resolve through the C declarations. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Vars)
open Scalar (Tokens Expr)
open Scalar.Parser (jump)

open Read

abbrev Parse := Read
abbrev slot := Mapped.Body.Parser.slot

def pointer (vs : Vars) : Parse Nat
  | .symbol "&" :: ts => slot vs ts
  | .name name :: ts => do return (← vs.id? (.deref (.name name)),ts)
  | _ => none

def bank : Parse Nat
  | .name "banks" :: .symbol "[" :: .number i :: .symbol "]" :: ts => some (i,ts)
  | _ => none

def flag : Parse Bool
  | .name "true" :: ts => some (true,ts)
  | .name "false" :: ts => some (false,ts)
  | _ => none

def expression : Parse Expr := Scalar.Parser.expression {}

private def transferOwner (vs : Vars) : Parse Prefix := do
  let i ← slot vs
  guard (vs.type? i == some .owner)
  let j ← after "=" (slot vs)
  guard (vs.type? j == some .owner)
  skip ";"
  return .transfer i j

private def callEffect (vs : Vars) : String → Parse Prefix
  | "vv_owner_drop" => Prefix.drop <$> pointer vs
  | "vv_rt_swap_banks" => do return .swap (← bank) (← after "," bank)
  | "vv_rt_save" => do return .save (← bank) (← after "," expression)
  | "vv_rt_forget_saved" => Prefix.erase <$> bank
  | "vv_rt_channel_close" => Prefix.close <$> flag
  | "vv_rt_read_published" => pure .readPublication
  | "vv_rt_txn_finish" => Prefix.commit <$> flag
  | _ => failure

def effect (vs : Vars) : Parse Prefix
  | .name fn :: .symbol "(" :: ts => (callEffect vs fn <* skip ");") ts
  | ts => transferOwner vs ts

private def argument (vs : Vars) : String → Parse Request
  | "vv_rt_channel_peer_closed" => pure .closed
  | "vv_rt_acquire_publication" => pure .acquire
  | "vv_rt_txn_poll" => pure .poll
  | "vv_rt_txn_submit" => pure .submit
  | "vv_rt_txn_reconcile" => pure .reconcile
  | "vv_rt_txn_abandon" => pure .abandon
  | "vv_rt_channel_send" => do return .send (← flag) (← after "," expression)
  | "vv_rt_channel_recv" => do
    let wait ← flag
    skip ","
    if ← accept "NULL" then return .receive wait none
    return .receive wait (some (← pointer vs))
  | "vv_rt_restore" => do return .restore (← bank) (← after "," (pointer vs))
  | "vv_rt_channel_matches" => Request.last <$> expression
  | "vv_rt_publish" => do
    let .symbol txt ← next | failure
    guard (txt.startsWith "\"")
    let some k := ((txt.drop 1).dropRight 1).toNat? | failure
    return .publish k
  | _ => failure

def request (vs : Vars) : Parse Request
  | .name "vv_rt_branch" :: ts => some (.branch,ts)
  | .name fn :: .symbol "(" :: ts => (argument vs fn <* skip ")") ts
  | _ => none

def predicate (vs : Vars) : Parse Last := do
  skip "if ("
  let neg ← accept "!"
  let op ← request vs
  let yes ← target ")"
  let no ← jump
  return if neg then .test op no yes else .test op yes no

end Vive.C.Service.Body.Parser
