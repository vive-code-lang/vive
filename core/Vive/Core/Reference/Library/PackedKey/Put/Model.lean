-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.From.Model
import Vive.Core.Reference.Library.OwnerMap.Write
import Vive.Core.Reference.Library.WordMap.Write.Read

/-! Packing requests one owner before the map can search for an
    existing key. Even a replacement may therefore refuse. -/
namespace Vive.Core.Reference.Library.PackedKey.Put
open Adapter
structure Request where
  r : Query
  table : OwnerMap.Table Key
  valid : OwnerMap.Table.Valid table
  read : WordMap.Pair Key → Value
  value : UInt64

namespace Request
variable (x : Request)
def pack : From.Input := ⟨x.r,0,x.r.len.toUInt64⟩
theorem len : x.pack.count.toNat=x.r.len := UInt64.toNat_ofNat_of_lt' x.r.sized
theorem full : x.pack.valid := by change 0+x.pack.count.toNat≤x.r.len; rw [x.len,Nat.zero_add];exact Nat.le_refl _
def offer := x.pack.result x.full
theorem equivalent : ContentKey.same x.offer x.r.key := by
  apply (Query.same (x.pack.part x.full) x.r x.r.mem.owners 0).mpr
  refine ⟨x.len,fun i h => ?_⟩
  rw [x.pack.byte x.full h];change x.r.data (0+i)=_;rw [Nat.zero_add]

def write : WordMap.Write.Request Key :=
  ⟨⟨x.table,x.valid,x.read,x.offer,x.r.policy,x.pack.memory⟩,x.value⟩
def packed := x.pack.request.allowed
def accepted := x.write.allocation.ok
def ok := x.packed && x.accepted
def proposal := x.write.proposal .upsert
def after := x.write.after .upsert
def released := release (ContentKey.stored x.offer) x.after
def memory := if x.packed then if x.accepted then x.after else x.released else x.pack.memory
def result := if x.ok then x.write.final .upsert else x.table
def args := #[some (x.table.owner x.read),Bytes.view x.r.view,some x.proposal]
def out := #[some (x.result.owner x.read),Bytes.view x.r.view,if x.ok then none else some x.proposal]
def work := x.pack.count.toNat/8+x.write.units
def spec : Call := ⟨x.args,x.r.mem,x.r.policy,x.work,x.ok,x.out,x.memory⟩

theorem legal : OwnerMap.Table.Valid x.result := by
  unfold result;split
  · exact OwnerMap.Write.valid ..
  · exact x.valid

theorem residents (y : WordMap.Pair Key) :
    y∈x.result.entries ↔ if x.ok ∧ ContentKey.same y.key x.r.key then y=x.write.item else y∈x.table.entries := by
  by_cases yes : x.ok
  · have write_ : x.write.writes .upsert := by
      have h := (Bool.and_eq_true_iff.mp yes).2
      change x.write.allocation.ok at h
      simp [WordMap.Write.Request.writes,h]
    rw [result,if_pos yes,OwnerMap.Write.residents]
    have eq : ContentKey.same y.key x.write.query=ContentKey.same y.key x.r.key := by
      change ContentKey.same y.key x.offer=_
      unfold ContentKey.same
      have h := of_decide_eq_true x.equivalent
      rw [h]
    simp only [yes,write_,eq]
    rfl
  · simp [result,yes]
end Request
end Vive.Core.Reference.Library.PackedKey.Put
