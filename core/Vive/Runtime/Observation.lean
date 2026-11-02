-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Grants
import Vive.Frontend.Names

namespace Vive.Runtime.Service

open Standard (Local Shared)

structure RunOptions where
  allocation : Bool := true
  branch : Bool := true
  deny : Option (Nat × Nat) := none
  channelIO : Bool := true
  cancel : Bool := false
  deliver : Bool := true
  ack : Bool := true

def RunOptions.parse (cfg : RunOptions) : List String → Frontend.Result RunOptions
  | [] => return cfg
  | "--allocation-fails" :: rest => parse {cfg with allocation := false} rest
  | "--branch-false" :: rest => parse {cfg with branch := false} rest
  | "--cancel" :: rest => parse {cfg with cancel := true} rest
  | "--undelivered" :: rest => parse {cfg with deliver := false} rest
  | "--lost-ack" :: rest => parse {cfg with ack := false} rest
  | "--channel-io-error" :: rest => parse {cfg with channelIO := false} rest
  | "--deny" :: bank :: epoch :: rest => do
    if cfg.deny.isSome then throw "--deny may only be supplied once"
    let some b := bank.toNat? | throw "expected bank number"
    let some n := epoch.toNat? | throw "expected epoch number"
    unless b < 2^64 && n < 2^64 do throw "bank or epoch exceeds a word"
    parse {cfg with deny := some (b,n)} rest
  | flag :: _ => throw s!"invalid run option '{flag}'"

private def token (name : String) := "\"" ++ name ++ "\""

private def jsonArray {α : Type} (render : α → String) (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map render) ++ "]"

private def jsonObject (fields : List (String × String)) :=
  "{" ++ String.intercalate "," (fields.map fun (key, value) => token key ++ ":" ++ value) ++ "}"

private def rowJson (row : System.Row) : String :=
  let value := match row.val with | .word w => toString w.toNat | _ => "null"
  jsonObject [("word", value), ("saved", jsonArray (toString ∘ UInt64.toNat) row.saved),
    ("receipts", jsonArray toString row.receipts), ("next", toString row.next), ("bank", toString row.bank)]

private def receiptJson (r : Resource.Receipt) : String :=
  let action := match r.action with | .abort => "abort" | .finish => "finish" | .dispose => "dispose"
  jsonObject [("id", toString r.id), ("action", token action)]

def observe (a : Grants) (ok : Bool) (x : Local) (g : Shared 3) : String := Id.run do
  let mut fields := []
  if a.ends.tx || a.ends.rx then
    let values := jsonArray (toString ∘ UInt64.toNat ∘ Protocol.Value.bits)
    let fifo := g.1.2
    fields := [("channel", jsonObject [("sent", values fifo.sent), ("received", values fifo.received),
      ("discarded", values fifo.discarded)])]
  if a.publication then
    fields := ("publication", x.2.1.elim "null" (toString ∘ AtomicLibrary.Local.value)) :: fields
  fields := ("status", token (if ok then "ok" else "err")) :: ("rows", jsonArray rowJson x.1.1) :: fields
  if a.transaction then
    let txn := g.2.2
    fields := ("transaction", jsonObject [("receipts", jsonArray receiptJson txn.receipts),
      ("applied", toString txn.applied)]) :: fields
  return jsonObject fields

end Vive.Runtime.Service
