-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Append.Model
import Vive.Core.Reference.Library.ByteCopy.Append.Reader

namespace Vive.Core.Reference.Library.BytePool.Append.Input
open Collection.Capacity
variable (x : Input)
def copy : ByteCopy.Append.Request where
  view:=x.r.view
  sized:=x.r.sized
  mem:=x.reserve.memory
  policy:=x.r.policy
  dst:=x.reserve.result.bytes_
  valid:=x.reserve.validResult.2

theorem fits (ok : x.ok) : x.copy.fits=true := by
  have h := (x.room ok).2
  rw [x.length] at h
  change decide ((x.pool.bytes.map Value.octet).size+x.r.len≤x.reserve.result.byteCap)=true
  rw [Array.size_map,decide_eq_true_eq];exact h

theorem packed : x.copy.items x.r.len=x.inserted.bytes.map Value.octet := by
  have byte : x.copy.byte=x.r.data := by
    funext i
    change x.reserve.memory.regions[x.r.view.region]![x.r.view.start+i]! = x.r.mem.regions[x.r.view.region]![x.r.view.start+i]!
    rw [x.reserve.regions.trans x.regions]
  unfold ByteCopy.Append.Request.items
  rw [byte]
  change x.pool.bytes.map Value.octet++ByteCopy.pack x.r.data x.r.len=(x.pool.bytes++x.key).map Value.octet
  simp [ByteCopy.pack,key,Spelling.ofQuery,List.map_map]

theorem transfer (ok : x.ok) : ByteCopy.Append.Reserved x.copy =
    ⟨#[some x.reserve.result.data,Bytes.view x.r.view],x.reserve.memory,x.r.policy,x.r.len,true,
     #[some x.inserted.data,Bytes.view x.r.view],x.reserve.memory⟩ := by
  unfold ByteCopy.Append.Reserved ByteCopy.Append.Request.spec ByteCopy.Append.Request.room
  simp only [↓reduceIte,retained,x.fits ok]
  rw [show x.copy.n=x.r.len from rfl,x.packed];rfl
end Vive.Core.Reference.Library.BytePool.Append.Input
