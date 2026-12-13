-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Syntax
import Vive.C.Mapped.Worker.Parser.Declarations

/-! Shared pieces of the service statement grammar. Indices of
pointer and value operands resolve through the C declarations. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Vars)
open Scalar (Tokens Expr)
open Scalar.Parser (jump)

abbrev Parse := Scalar.TokenReader

def slot (vs : Vars) : Parse Nat := fun ts => do
  let (p,ts) ← Mapped.Body.Parser.place ts
  return (← vs.id? p,ts)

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

private def toClose (k : Prefix) : Parse Prefix
  | .symbol ")" :: .symbol ";" :: ts => some (k,ts)
  | _ => none

private def transferOwner (vs : Vars) : Parse Prefix := fun ts => do
  let (i,.symbol "=" :: ts) ← slot vs ts | none
  guard (vs.type? i == some .owner)
  let (j,.symbol ";" :: ts) ← slot vs ts | none
  guard (vs.type? j == some .owner)
  return (.transfer i j,ts)

def effect (vs : Vars) : Parse Prefix
  | .name "vv_owner_drop" :: .symbol "(" :: ts => do
    let (src,ts) ← pointer vs ts
    toClose (.drop src) ts
  | .name "vv_rt_swap_banks" :: .symbol "(" :: ts => do
    let (i,.symbol "," :: ts) ← bank ts | none
    let (j,ts) ← bank ts
    toClose (.swap i j) ts
  | .name "vv_rt_save" :: .symbol "(" :: ts => do
    let (i,.symbol "," :: ts) ← bank ts | none
    let (x,ts) ← expression ts
    toClose (.save i x) ts
  | .name "vv_rt_forget_saved" :: .symbol "(" :: ts => do
    let (i,ts) ← bank ts
    toClose (.erase i) ts
  | .name "vive_channel_close" :: .symbol "(" :: ts => do
    let (tx,ts) ← flag ts
    toClose (.close tx) ts
  | .name "vive_read_published" :: .symbol "(" :: ts => toClose .readPublication ts
  | .name "vive_txn_finish" :: .symbol "(" :: ts => do
    let (done,ts) ← flag ts
    toClose (.commit done) ts
  | ts => transferOwner vs ts

private def empty : String → Option Request
  | "vive_channel_peer_closed" => some .closed
  | "vive_acquire_publication" => some .acquire
  | "vive_txn_poll" => some .poll
  | "vive_txn_submit" => some .submit
  | "vive_txn_reconcile" => some .reconcile
  | "vive_txn_abandon" => some .abandon
  | _ => none

private def argument (vs : Vars) (func : String) (ts : Tokens) : Option (Request × Tokens) := do
  if let some k := empty func then return (k,ts)
  match func with
  | "vive_channel_send" =>
    let (wait,.symbol "," :: ts) ← flag ts | none
    let (v,ts) ← expression ts
    return (.send wait v,ts)
  | "vive_channel_recv" =>
    let (wait,.symbol "," :: ts) ← flag ts | none
    if let .name "NULL" :: ts := ts then return (.receive wait none,ts)
    let (i,ts) ← pointer vs ts
    return (.receive wait (some i),ts)
  | "vv_rt_restore" =>
    let (i,.symbol "," :: ts) ← bank ts | none
    let (j,ts) ← pointer vs ts
    return (.restore i j,ts)
  | "vive_channel_matches" =>
    let (v,ts) ← expression ts
    return (.last v,ts)
  | "vive_publish" =>
    let .symbol txt :: ts := ts | none
    guard (txt.startsWith "\"")
    return (.publish (← ((txt.drop 1).dropRight 1).toNat?),ts)
  | _ => none

def request (vs : Vars) : Parse Request
  | .name "vv_rt_branch" :: ts => some (.branch,ts)
  | .name fn :: .symbol "(" :: ts => do
    let (k,.symbol ")" :: tail) ← argument vs fn ts | none
    return (k,tail)
  | _ => none

def predicate (vs : Vars) : Parse Last
  | .name "if" :: .symbol "(" :: ts => do
    let (neg,ts) := match ts with | .symbol "!" :: tail => (true,tail) | _ => (false,ts)
    let (op,.symbol ")" :: ts) ← request vs ts | none
    let (yes,ts) ← jump ts
    let (no,ts) ← jump ts
    return (if neg then .test op no yes else .test op yes no,ts)
  | _ => none

end Vive.C.Service.Body.Parser
