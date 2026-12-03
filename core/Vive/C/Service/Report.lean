-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonInput

/-! The structured service report. Object field order is immaterial;
the row order and every library receipt sequence are observed. -/
namespace Vive.C.Service

structure Row where
  bank : UInt64
  next : UInt64 := 0
  word : Option UInt64 := none
  receipts : List UInt64 := []
  saved : List UInt64 := []
  deriving DecidableEq, Repr

structure ChannelReport where
  sent : List UInt64
  received : List UInt64
  discarded : List UInt64
  deriving DecidableEq, Repr

structure TransactionReport where
  applied : Nat
  receipts : List (Nat × String)
  deriving DecidableEq, Repr

structure Report where
  ok : Bool
  rows : List Row
  channel : Option ChannelReport := none
  publication : Option (Option Nat) := none
  transaction : Option TransactionReport := none
  deriving DecidableEq, Repr

structure Response where
  status : Int
  report : Option Report
  deriving DecidableEq, Repr

def Response.failure : Response := ⟨2,none⟩

def Response.ordinary (observe : Bool) (r : Report) : Response :=
  if observe then ⟨0,some r⟩ else ⟨if r.ok then 0 else 1,none⟩

namespace Report
open Lean (Json)
abbrev Read (α : Type) := Json → Except String α

private def fields (obj : Json) (allowed : List String) : Except String Unit := do
  let obj ← obj.getObj?
  unless obj.fold (fun ok key _ => ok && allowed.contains key) true do throw "unexpected service report field"

private def word : Read UInt64 := fun x => do
  let v ← x.getNat?
  if v ≥ 2^64 then throw "value exceeds a word"
  return v.toUInt64

private def array (parse : Read α) : Read (List α) := fun j => do (← j.getArr?).toList.mapM parse

private def orNull (parse : Read α) : Read (Option α)
  | .null => .ok none
  | v => (parse v).map some

private def optional (obj : Json) (key : String) (parse : Read α) : Except String (Option α) :=
  match obj.getObjVal? key with
  | .ok v => (parse v).map some
  | .error _ => .ok none

private def row (j : Json) : Except String Row := do
  fields j ["bank","next","word","receipts","saved"]
  let bank ← word (← j.getObjVal? "bank")
  let next ← word (← j.getObjVal? "next")
  let w ← orNull word (← j.getObjVal? "word")
  let receipts ← array word (← j.getObjVal? "receipts")
  let saved ← array word (← j.getObjVal? "saved")
  return ⟨bank,next,w,receipts,saved⟩

private def fifo (j : Json) : Except String ChannelReport := do
  fields j ["sent","received","discarded"]
  let sent ← array word (← j.getObjVal? "sent")
  let received ← array word (← j.getObjVal? "received")
  let discarded ← array word (← j.getObjVal? "discarded")
  return ⟨sent,received,discarded⟩

private def receipt (j : Json) : Except String (Nat × String) := do
  fields j ["id","action"]
  return (← (← j.getObjVal? "id").getNat?,← (← j.getObjVal? "action").getStr?)

private def txn (j : Json) : Except String TransactionReport := do
  fields j ["applied","receipts"]
  return ⟨← (← j.getObjVal? "applied").getNat?,← array receipt (← j.getObjVal? "receipts")⟩

def decode (text : String) : Except String Report := do
  let j ← JsonInput.parse text
  fields j ["status","rows","channel","publication","transaction"]
  let status ← (← j.getObjVal? "status").getStr?
  unless ["ok","err"].contains status do throw "invalid service status"
  let rows ← array row (← j.getObjVal? "rows")
  let channel ← optional j "channel" fifo
  let publication ← optional j "publication" (orNull Json.getNat?)
  let transaction ← optional j "transaction" txn
  return ⟨status == "ok",rows,channel,publication,transaction⟩

end Report
end Vive.C.Service
