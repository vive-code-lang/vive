-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.State

/-! Bridge the fast scalar/owner service operations and the typed
representation used for struct members and buffer elements. A receipt
belongs to the C descriptor, including when its length is zero. -/
namespace Vive.C.Service.Body
open Vive.C.Storage (Ty Types Data Address Location Value)

def Handle.pack (h : Handle) : Option Value := do
  let addr := h.ptr.elim Address.null (fun i => Address.whole (.owned i) (8*h.count))
  let (bank,epoch) := h.stamp.getD (0,0)
  Value.record [] "vv_owner" [.pointer ⟨.u64,addr,false⟩,.nat h.count,.bool h.stamp.isSome,.word bank,.word epoch]

def Handle.unpack (v : Value) : Option Handle := do
  let loc ← (← v.field [] "data").asPointer
  guard (loc.addr.pos == 0)
  let count ← (← v.field [] "len").asNat
  let ptr ← match loc.addr.base with
    | .null => do guard (count == 0); some none
    | .owned i => do guard (8*count == loc.addr.stop); some (some i)
    | _ => none
  let marked ← (← v.field [] "issued").truth
  let stamp ← if marked then do
    let b ← (← v.field [] "bank").asWord
    let e ← (← v.field [] "epoch").asWord
    some (some (b,e))
  else some none
  return ⟨ptr,count,stamp⟩

private def text (bs : Array UInt8) : Option Value :=
  Value.record [] "vv_bytes" [.pointer ⟨.u8,Address.whole (.literal bs) bs.size,true⟩,.nat bs.size]

def Datum.pack (ts : Types) (d : Datum) (ty : Ty) : Option Data := do
  match d with
  | .stored actual data => guard (ts.same ty actual); return data
  | .word w => Storage.encode ts ty (.word w)
  | .owner h => Storage.encode ts ty (← h.pack)
  | .bytes bs => Storage.encode ts ty (← text bs)

def Datum.unpack (ts : Types) (ty : Ty) (data : Data) : Option Datum := do
  if ty == .u64 then return .word (← (← Storage.decode ts ty data).asWord)
  if ty == .named "vv_owner" then return .owner (← Handle.unpack (← Storage.decode ts ty data))
  return .stored ty data

end Vive.C.Service.Body
