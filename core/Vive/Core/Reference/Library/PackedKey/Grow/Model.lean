-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Padding
import Vive.Core.IndexedBuffer

/-! Length can increase in the existing last word. Only additional
    words request storage and each new word starts at zero. -/
namespace Vive.Core.Reference.Library.PackedKey.Grow
structure Request extends Zero.Input where
  key : Key
  sized : key.sized
namespace Request
variable (x : Request)

def longer := decide (x.key.size.toNat<x.n.toNat)
def width := x.key.data.cells.size
def plan := if x.groups≤x.width then (true,x.mem) else Reference.request x.policy x.mem (x.groups-x.width)
def extra := IndexedBuffer.extend x.key.data.cells x.groups 0

theorem size : x.extra.size=max x.width x.groups := by
  simp only [extra,IndexedBuffer.extend,Array.size_append,Array.size_replicate,width];omega
theorem keep (h : x.groups≤x.width) : x.extra=x.key.data.cells := by
  unfold extra IndexedBuffer.extend
  change x.groups≤x.key.data.cells.size at h
  rw [Nat.sub_eq_zero_of_le h,Array.replicate_zero,Array.append_empty]
def larger : Key :=
  ⟨⟨x.key.data.id,x.extra,by
    rw [x.size]
    have old : x.width<UInt64.size := x.key.data.fits
    have more : x.groups<UInt64.size := x.fit
    omega⟩,x.n⟩
def reply := if x.longer then x.plan else (true,x.mem)
def result := if x.longer && x.plan.1 then x.larger else x.key
def args (k : Key) := #[some (ContentKey.stored k),word x.n]
def spec : Adapter.Call := ⟨x.args x.key,x.mem,x.policy,0,x.reply.1,x.args x.result,x.reply.2⟩

theorem enough (yes : x.longer) : x.width≤x.groups := by
  unfold width;rw [x.sized]
  have h : x.key.size.toNat<x.n.toNat := of_decide_eq_true yes
  unfold Zero.Input.groups extent;omega
theorem grown (h : x.longer) : x.larger.sized := by
  change x.extra.size=x.groups;rw [x.size,Nat.max_eq_right (x.enough h)]
theorem sizedResult : x.result.sized := by
  unfold result;split
  · rename_i h;exact x.grown (Bool.and_eq_true_iff.mp h).1
  · exact x.sized
theorem unchanged (h : x.reply.1=false) : x.result=x.key := by
  unfold reply at h;split at h
  · simp [result,h]
  · contradiction

private theorem old (h : i/8<x.width) : x.larger.octet i=x.key.octet i := by
  change Bytes.Lanes.bytes (x.extra[i/8]!) (i%8)=_
  unfold extra Key.octet
  simp only [getElem!_def,IndexedBuffer.extend_old _ _ h]
theorem preserved (h : i<x.key.size.toNat) : x.result.octet i=x.key.octet i := by
  unfold result;split
  · apply x.old;unfold width;rw [x.sized];unfold extent;omega
  · rfl

private theorem trailing (pad : x.key.padded) (lo : x.key.size.toNat≤i) (hi : i/8<x.groups) :
    x.larger.octet i=0 := by
  by_cases original : i/8<x.width
  · rw [x.old original];exact pad _ lo original
  change Bytes.Lanes.bytes (x.extra[i/8]!) (i%8)=0
  have z : x.extra[i/8]?=some 0 := IndexedBuffer.extend_new _ _ (Nat.le_of_not_gt original) hi
  simp [getElem!_def,z,Bytes.Lanes.bytes,Bytes.Lanes.stream,Bytes.Lanes.lane,Endian.digit]

theorem zeroes (pad : x.key.padded) (lo : x.key.size.toNat≤i) (hi : i<x.result.size.toNat) :
    x.result.octet i=0 := by
  unfold result at hi ⊢;split at hi <;>rename_i h
  · rw [if_pos h];apply x.trailing pad lo;change i<x.n.toNat at hi;unfold Zero.Input.groups extent;omega
  · omega

theorem padded (pad : x.key.padded) : x.result.padded := by
  unfold result;split
  · rename_i h
    have yes := (Bool.and_eq_true_iff.mp h).1
    have g : x.key.size.toNat < x.n.toNat := of_decide_eq_true yes
    intro i lo hi
    rw [x.grown yes] at hi
    exact x.trailing pad (Nat.le_trans (Nat.le_of_lt g) lo) hi
  · exact pad

end Request
end Vive.Core.Reference.Library.PackedKey.Grow
