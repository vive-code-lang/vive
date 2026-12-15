-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.Collection.Dense.Batch.Prepare

/-! Filling may replace an interior range, or trim and extend the vector.
    Both paths preserve the prefix and put the seed at every written index. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Collection.Dense.Batch

structure Request where
  cap : Nat
  live : Array Value
  fit : cap < 2^64
  valid : live.size ≤ cap
  first : UInt64
  count : UInt64
  value : Value
  mem : Memory
  policy : RunPolicy

namespace Request
variable (r : Request)
abbrev start := r.first.toNat
abbrev width := r.count.toNat
def stop := r.start + r.width
def args (xs : Array Value) : Slots := #[some (.buffer r.cap xs),word r.first,word r.count,some r.value]
def ok := decide (r.start ≤ r.live.size ∧ r.stop ≤ r.cap)
def prepare : Prepare.Request where
  cap := r.cap
  items := r.live
  length := r.first
  stop := r.stop.toUInt64
  fit := r.fit
  valid := r.valid
  mem := r.mem
  policy := r.policy
def trimmed := r.live.size < r.stop
instance : Decidable r.trimmed := inferInstanceAs (Decidable (_ < _))
def after := if r.trimmed then r.prepare.after else r.mem
def kept := r.live.toList.take r.start
def source := if r.trimmed then r.prepare.prefix_ else r.live
def result := (r.kept ++ List.replicate r.width r.value ++ r.live.toList.drop r.stop).toArray
def spec : Adapter.Call :=
  ⟨r.args r.live,r.mem,r.policy,if r.ok then r.width else 0,r.ok,
    r.args (if r.ok then r.result else r.live),if r.ok then r.after else r.mem⟩
theorem prepared (safe : r.stop < 2^64) : r.prepare.ok = r.ok := by
  simp [prepare,Prepare.Request.ok,ok,start,UInt64.toNat_ofNat_of_lt' safe]

/-- The growth path has disposed its covered suffix. On the other
    path the whole destination is already initialized. -/
theorem filled (good : r.ok) :
    IndexedBuffer.fillRange r.source r.cap (some r.start) r.stop r.value = some r.result := by
  obtain ⟨at_,room⟩ := of_decide_eq_true good
  have order : r.start ≤ r.stop := Nat.le_add_right ..
  have length : r.start ≤ r.source.size := by
    unfold source
    split
    · simp [prepare,Prepare.Request.prefix_,Compaction.Truncate.kept,Nat.min_eq_left at_]
    · exact at_
  unfold IndexedBuffer.fillRange
  rw [Option.getD_some,if_pos ⟨length,order,room⟩]
  apply congrArg some
  apply Array.toList_inj.mp
  have count : r.stop-r.start = r.width := Nat.add_sub_cancel_left ..
  simp only [result,IndexedBuffer.splice,Array.take,Array.drop,Array.toList_append,Array.toList_replicate,
    Array.toList_extract,List.extract_eq_drop_take,List.toList_toArray,List.drop_zero,Nat.sub_zero,count,kept]
  rw [List.take_of_length_le (l:=r.source.toList.drop r.stop) (by simp)]
  unfold source
  split
  · rename_i grow
    have empty : r.live.toList.drop r.stop = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_lt grow)
    have short : (r.live.toList.take r.start).drop r.stop = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take];omega)
    simp [prepare,Prepare.Request.prefix_,Compaction.Truncate.kept,short,empty,List.take_take,start]
  · rfl

end Request
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
