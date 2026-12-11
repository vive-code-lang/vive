-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.State

namespace Vive.Runtime.Service

open Standard (Local Shared)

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
