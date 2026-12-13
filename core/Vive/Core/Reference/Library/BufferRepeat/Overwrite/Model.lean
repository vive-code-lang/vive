-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Fill
import Vive.Core.Reference.Library.Collection.Dense.Batch.Prepare

/-! Filling may replace an interior range, or trim and extend the vector.
    Both paths preserve the prefix and put the seed at every written index. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Collection.Dense.Batch

structure Request (wordCopy : Bool) where
  cap : Nat
  live : Array Value
  fit : cap < 2^64
  valid : live.size ≤ cap
  first : UInt64
  count : UInt64
  value : Value
  seed : Seed wordCopy value
  mem : Memory
  policy : RunPolicy

namespace Request
variable (r : Request w)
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
def tail := if r.trimmed then [] else r.live.toList.drop r.start
def pattern (k : Nat) := (r.kept ++ List.replicate k r.value ++ r.tail.drop k).toArray
def result := (r.kept ++ List.replicate r.width r.value ++ r.live.toList.drop r.stop).toArray
def spec : Adapter.Call :=
  ⟨r.args r.live,r.mem,r.policy,if r.ok then r.width else 0,r.ok,
    r.args (if r.ok then r.result else r.live),if r.ok then r.after else r.mem⟩
theorem prepared (safe : r.stop < 2^64) : r.prepare.ok = r.ok := by
  simp [prepare,Prepare.Request.ok,ok,start,UInt64.toNat_ofNat_of_lt' safe]
theorem length_kept (good : r.ok) : r.kept.length = r.start := by
  simp [kept,Nat.min_eq_left (of_decide_eq_true good).1]
theorem size (good : r.ok) (inside : k ≤ r.width) :
    (r.pattern k).size = if r.trimmed then r.start+k else r.live.size := by
  simp only [pattern,List.size_toArray,List.length_append,List.length_replicate,r.length_kept good,tail,List.length_drop]
  by_cases growth : r.trimmed <;> simp [growth]
  simp only [trimmed,stop] at growth
  omega
theorem zero : r.pattern 0 = if r.trimmed then r.prepare.prefix_ else r.live := by
  by_cases growth : r.trimmed <;> simp [pattern,tail,kept,prepare,Prepare.Request.prefix_,Compaction.Truncate.kept,start,growth]
theorem complete : r.pattern r.width = r.result := by
  by_cases growth : r.trimmed
  · have empty : r.live.toList.drop r.stop = [] := List.drop_eq_nil_of_le (by simpa only [Array.length_toList] using Nat.le_of_lt growth)
    simp [result,pattern,tail,growth,empty]
  · simp [result,pattern,tail,growth,List.drop_drop,stop,Nat.add_comm]
variable {k n : Nat}

private theorem slice (ok : r.ok) (width : n ≤ k) :
    (r.pattern k).extract r.start (r.start+n) = (List.replicate n r.value).toArray := by
  apply Array.toList_inj.mp
  simp only [Array.toList_extract,List.extract_eq_drop_take,pattern,List.toList_toArray]
  rw [List.append_assoc,←r.length_kept ok,List.drop_left]
  rw [Nat.add_sub_cancel_left,List.take_append_of_le_length (by simpa using width)]
  simp [Nat.min_eq_left width]

theorem extend (ok : r.ok) (more : r.trimmed) (width : n ≤ k) (stop : k+n ≤ r.width) :
    IndexedBuffer.extendWithin (r.pattern k) r.cap r.start (r.start+n) = some (r.pattern (k+n)) := by
  have len : (r.pattern k).size = r.start+k := by rw [r.size ok (by omega),if_pos more]
  have cap := (of_decide_eq_true ok).2
  unfold Request.stop at cap
  rw [IndexedBuffer.extendWithin,if_pos (by omega),r.slice ok width]
  apply congrArg some
  apply Array.toList_inj.mp
  simp [pattern,tail,more,List.append_assoc]

theorem copy (ok : r.ok) (fixed : ¬r.trimmed) (width : n ≤ k) (stop : k+n ≤ r.width) :
    IndexedBuffer.copyWithin (r.pattern k) r.start (r.start+n) (r.start+k) = some (r.pattern (k+n)) := by
  have len : (r.pattern k).size = r.live.size := by rw [r.size ok (by omega),if_neg fixed]
  have cap : r.start+r.width ≤ r.live.size := Nat.le_of_not_gt fixed
  rw [IndexedBuffer.copyWithin,if_pos (by omega),r.slice ok width,Nat.add_sub_cancel_left]
  apply congrArg some
  apply Array.toList_inj.mp
  have size_ : (r.kept ++ List.replicate k r.value).length = r.start+k := by simp [r.length_kept ok]
  simp only [IndexedBuffer.splice,Array.toList_append,Array.drop,Array.take,Array.toList_extract,
    List.extract_eq_drop_take,List.drop_zero,Nat.sub_zero,
    pattern,List.toList_toArray]
  rw [←size_,List.take_left,←List.drop_drop,List.drop_left,List.drop_drop]
  simp [List.append_assoc]
  apply List.take_of_length_le; simp only [List.length_drop]; omega

theorem changeOne (ok : r.ok) (inside : r.start+k < (r.pattern k).size) :
    (r.pattern k).set (r.start+k) r.value inside = r.pattern (k+1) := by
  have size_ : (r.kept ++ List.replicate k r.value).length = r.start+k := by simp [r.length_kept ok]
  have nonempty : r.tail.drop k ≠ [] := by
    intro h
    simp [pattern,h,r.length_kept ok] at inside
  apply Array.toList_inj.mp
  simp only [Array.toList_set,pattern,List.toList_toArray]
  rw [List.set_append_right _ _ (by omega),size_,Nat.sub_self,←List.replicate_append_replicate]
  simp only [List.append_assoc,List.replicate_one]
  have rem : r.tail.drop (k+1) = (r.tail.drop k).drop 1 := by simp [List.drop_drop]
  rw [rem]
  cases eq : r.tail.drop k with
  | nil => contradiction
  | cons _ _ => rfl

end Request
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
