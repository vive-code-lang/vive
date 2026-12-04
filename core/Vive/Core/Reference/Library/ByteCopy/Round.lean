-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Model
import Vive.Core.Reference.Library.Collection.Delegate

/-! The selected capacity calculation rounds a representable byte
    count up to its least eight-byte multiple before allocation. -/
namespace Vive.Core.Reference.Library.ByteCopy

namespace Round
open Collection
open Collection.Construction (limit)
open Collection.Construction.Text (max align padded)
def n := arg "length"
def plan : Contract :=
  let args := [some (bits n),none]
  ⟨args,Construction.Text.check n (success [bits n,bits (align n)]) (refuse args)⟩
def capacity (r : Request) := Mode.vector.capacity r
def accepted (r : Request) := decide (Mode.vector.accepts r)
def out (r : Request) := if accepted r then word (capacity r).toUInt64 else none
def spec (r : Request) : Adapter.Call :=
  ⟨#[word r.count,none],r.mem,r.policy,0,accepted r,#[word r.count,out r],r.mem⟩
def input (r : Request) : Input := {scalar:= fun _ => r.count,mem:=r.mem,policy:=r.policy}
theorem equivalent (r : Request) : plan.spec (input r)=spec r := by
  have len : index (input r) n=r.len := r.size
  have top : index (input r) limit=max := rfl
  have accepts : accepted r=decide (r.len≤max) := by simp [accepted,Mode.accepts]
  simp only [plan,Contract.spec,Contract.answer,Construction.Text.check,Adapter.Diagram.eval,Laws.lt,Laws.le,len,top]
  by_cases h : r.len≤max
  · have low : index (input r) n≤max := by rw [len]; exact h
    have room : r.len≤index (input r) (padded n) := by rw [Construction.Text.plus low,len]; omega
    have aligned : index (input r) (align n)=capacity r := by rw [Construction.Text.aligned low,len]; rfl
    have val : value (input r) (bits (align n))=Value.word (capacity r).toUInt64 := by
      rw [←aligned]; simp [index]
    simp only [decide_eq_false (Nat.not_lt.mpr h),decide_eq_true room,Bool.false_eq_true,↓reduceIte,
      success,Adapter.Diagram.eval,spec,out,accepts,decide_eq_true h]
    change Adapter.Call.mk #[word r.count,none] r.mem r.policy 0 true #[word r.count,some (value (input r) (bits (align n)))] r.mem=_
    rw [val]
  · simp only [decide_eq_true (Nat.lt_of_not_ge h),↓reduceIte,refuse,Adapter.Diagram.eval,spec,out,accepts,decide_eq_false h]
    rfl
def read? := Delegate.lift (c:=plan) spec input equivalent
theorem fit (r : Request) (h : accepted r) : (capacity r).toUInt64.toNat=capacity r := by
  have le : r.len≤max := by simpa [accepted,Mode.accepts] using h
  apply UInt64.toNat_ofNat_of_lt'
  change Construction.Text.alignUp r.len < 2^64
  unfold Construction.Text.max at le; unfold Construction.Text.alignUp; omega
end Round

end Vive.Core.Reference.Library.ByteCopy
