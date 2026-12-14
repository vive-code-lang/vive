-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Append.Worker
import Vive.Core.Reference.Library.Rearrange.Rotate

/-! The splice reserves before removing anything. The subsequent
    transfer can therefore append the donor without another request. -/
namespace Vive.Core.Reference.Library.VectorSplice
open Machine
open Collection
open Collection.Dense

abbrev Appender (p : Checked) := Worker p (Append.Kernel p)
abbrev Rotator (p : Checked) := Worker p (Rearrange.Rotate.Certificate p)

private theorem spare (r : Append.Request) (enough : r.dst.len+r.src.len ≤ r.dst.cap) :
    r.allocation = ⟨true,r.dst.cap,r.mem⟩ := by
  have eq_ : Capacity.next r.reserve Append.mode = r.dst.cap := by
    unfold Capacity.next
    change (if r.dst.len+r.src.len.toUInt64.toNat ≤ r.dst.cap then r.dst.cap else _) = _
    rw [UInt64.toNat_ofNat_of_lt' (sized r.source),if_pos enough]
  have cap := r.dest.2
  unfold Append.Request.allocation Capacity.result
  rw [eq_,if_pos cap]
  exact Capacity.unchanged r.reserve

theorem Appender.reserved (w : Appender p) (r : Append.Request) (enough : r.dst.len+r.src.len ≤ r.dst.cap) :
    Returns p r.policy (w.cert.cost.bound r.src.len) (frame w.proc (Append.fields r.dst r.src))
      r.mem true (Append.fields (extend r.dst r.src.items.toList) ⟨r.src.cap,#[]⟩) r.mem := by
  have call_ := w.cert.runs r
  have ok := spare r enough
  dsimp only [Adapter.Call.runs,Append.spec] at call_
  have same : r.resized = r.dst := by simp [Append.Request.resized,ok]
  by_cases empty : r.src.len=0
  · have nil_ : r.src.items=#[] := Array.eq_empty_of_size_eq_zero empty
    have src : r.src = ⟨r.src.cap,#[]⟩ := by rw [←nil_]
    simpa only [Append.Request.result,empty,↓reduceIte,nil_,Array.toList_empty,append_nil,←src] using call_
  · simpa only [Append.Request.result,empty,ok,↓reduceIte,Append.Request.merged,same,
      Append.Request.empty,prefix_,List.take_zero] using call_

/-- Insert a staged tail at the cut by rotating just the intervening suffix. -/
theorem Rotator.install (w : Rotator p) (xs tail_ : List Value) (cap : Nat) (cut : UInt64)
    (inside : cut.toNat ≤ xs.length) (fits : xs.length+tail_.length < UInt64.size) :
    let r := Rearrange.Rotate.Range.mk cap cut xs.length.toUInt64 (xs.length+tail_.length).toUInt64
    Returns p policy (31+6*(xs.length+tail_.length)) (frame w.proc (r.args (xs++tail_)))
      m true (r.args (xs.take cut.toNat ++ tail_ ++ xs.drop cut.toNat)) m := by
  intro r
  let pre := xs.take cut.toNat
  let suffix_ := xs.drop cut.toNat
  have prelen : pre.length=cut.toNat := by simp [pre,Nat.min_eq_left inside]
  have split : pre ++ suffix_ = xs := List.take_append_drop _ _
  have len : pre.length+suffix_.length=xs.length := by rw [←List.length_append,split]
  have rotated := w.cert.blocks (r:=r) (m:=m) (policy:=policy) pre suffix_ tail_ []
    (by simpa only [split,List.append_nil,List.length_append] using fits)
    (prelen.symm) (by dsimp only [r];rw [len,UInt64.toNat_ofNat_of_lt' (by omega)])
    (by dsimp only [r];rw [len,UInt64.toNat_ofNat_of_lt' fits])
  rw [List.append_nil,List.append_nil,split] at rotated
  exact rotated.extend (by omega)

end Vive.Core.Reference.Library.VectorSplice
