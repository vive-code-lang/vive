-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Reserve.Model
import Vive.Core.Reference.Library.BytePool.Spelling.Key
import Vive.Core.Reference.Library.ByteCopy.Append.Model

namespace Vive.Core.Reference.Library.BytePool
open Collection.Capacity

private theorem regions (r : Collection.Capacity.Request s) :
    (result r mode).mem.regions=r.mem.regions := by
  unfold result acquire Reference.request
  dsimp only
  repeat' split
  all_goals rfl

theorem Reserve.Input.regions (x : Reserve.Input) : x.memory.regions=x.mem.regions := by
  have a : x.rows.mem.regions=x.mem.regions := BytePool.regions x.first
  have b : x.arena.mem.regions=x.rows.mem.regions := BytePool.regions x.second
  unfold memory;split
  · exact b.trans a
  · exact a

theorem Pool.lengths {p : Pool} (valid : p.valid) : p.entries.size<UInt64.size ∧ p.bytes.size<UInt64.size := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := valid
  simp only [entries_,bytes_,State.len,Array.size_map] at a b c d
  change p.rowCap≤2^64-1 at b
  change p.byteCap≤2^64-1 at d
  change p.entries.size<2^64 ∧ p.bytes.size<2^64
  omega

namespace Append
structure Input where
  r : PackedKey.Query
  pool : Pool
  valid : pool.valid
  mem : Memory
  regions : mem.regions=r.mem.regions
  hash : UInt64
  value : Value

namespace Input
variable (x : Input)
def reserve : Reserve.Input := ⟨x.pool,x.valid,1,x.r.len.toUInt64,x.r.policy,x.mem⟩
def ok := x.reserve.ok
def key := (Spelling.ofQuery x.r).val
def row : Entry := ⟨x.pool.bytes.size.toUInt64,x.r.len.toUInt64,x.value⟩
def inserted := {x.reserve.result with bytes:=x.pool.bytes++x.key,entries:=x.pool.entries.push x.row}
def result := if x.ok then x.inserted else x.reserve.result
def slots (s : Pool) (v : Option Value) := #[some s.record,Bytes.view x.r.view,word x.hash,v]
def spec : Adapter.Call :=
  ⟨x.slots x.pool (some x.value),x.mem,x.r.policy,x.r.len,x.ok,
   x.slots x.result (if x.ok then none else some x.value),x.reserve.memory⟩

theorem length : x.key.size=x.r.len := Spelling.length _
theorem start : x.row.lo=x.pool.bytes.size := UInt64.toNat_ofNat_of_lt' (Pool.lengths x.valid).2
theorem stop : x.row.hi=x.pool.bytes.size+x.key.size := by
  rw [Entry.hi,x.start,x.length];congr 1;exact UInt64.toNat_ofNat_of_lt' x.r.sized
theorem spelling : x.row.within x.inserted ∧ x.row.bytes x.inserted=x.key := by
  unfold Entry.within Entry.bytes;rw [x.start,x.stop];simp [inserted];omega
theorem preserves {e : Entry} (h : e.within x.pool) : e.within x.inserted ∧ e.bytes x.inserted=e.bytes x.pool := by
  unfold Entry.within at h ⊢
  unfold Entry.bytes inserted
  simp only [Array.size_append,Array.extract_append,Nat.sub_eq_zero_of_le h]
  exact ⟨by omega,by simp⟩
theorem room (ok : x.ok) :
    x.pool.entries.size<x.reserve.result.rowCap ∧ x.pool.bytes.size+x.key.size≤x.reserve.result.byteCap := by
  have h := x.reserve.room ok
  change x.pool.entries.size+1≤_ ∧ x.pool.bytes.size+x.r.len.toUInt64.toNat≤_ at h
  rw [UInt64.toNat_ofNat_of_lt' x.r.sized] at h;rw [x.length];exact h

theorem validResult : x.result.valid := by
  have h := x.reserve.validResult
  unfold result;split
  · rename_i yes
    have dims := x.room yes
    refine ⟨⟨?_,h.1.2⟩,⟨?_,h.2.2⟩⟩
    · simpa [Pool.entries_,State.len,inserted] using dims.1
    · simpa [Pool.bytes_,State.len,inserted] using dims.2
  · exact h

end Input
end Append
end Vive.Core.Reference.Library.BytePool
