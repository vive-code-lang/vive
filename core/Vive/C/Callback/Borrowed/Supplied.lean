-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Host

/-! Connect the actual C initializer and callback argument sequence to the logical typed payload, including the signed grade representation and the exact prefix length. The native client returns the first weight’s product with the key plus the bias, refusing precisely when the supplied count is zero. -/
namespace Vive.C.Callback.Borrowed

open Core.Reference.Library.BorrowedCallback (returns)
namespace Host

def Sample.result (s : Sample) (bias : UInt64) :=
  if s.count = 0 then none else some (bias + s.key*s.weights[0]!)

private theorem Sample.size (s : Sample) (h : s.count.toNat ≤ s.weights.size) : s.packet.data.size = s.count.toNat := by
  simp [Sample.packet,Array.toSubarray,Subarray.size,h]

theorem Sample.formula (s : Sample) (h : s.count.toNat ≤ s.weights.size) :
    returns bias .weigh s.packet = s.result bias := by
  have size_ := s.size h
  change s.packet.data[0]?.map (fun w => bias + s.key*w) = _
  unfold Sample.result
  by_cases empty_ : s.count = 0
  · have none_ : ¬0 < s.packet.data.size := by simp [size_,empty_]
    rw [if_pos empty_,getElem?_neg s.packet.data 0 none_]
    rfl
  · have ok : 0 < s.count.toNat := by
      have : s.count.toNat ≠ 0 := fun h => empty_ (UInt64.toNat_inj.mp h)
      omega
    have inside : 0 < s.weights.size := Nat.lt_of_lt_of_le ok h
    have fit : 0 < s.packet.data.size := size_.symm ▸ ok
    rw [if_neg empty_,getElem?_pos s.packet.data 0 fit,getElem!_pos s.weights 0 inside]
    have first : s.packet.data[0] = s.weights[0] := by
      have raw : s.packet.data.array = s.weights := by simp [Sample.packet,Array.toSubarray,h]
      have begin_ : s.packet.data.start = 0 := by simp [Sample.packet,Array.toSubarray,h]
      change s.packet.data.array[s.packet.data.start+0]'(by simp [begin_,raw,inside]) = _
      simp only [begin_,raw,Nat.add_zero]
    rw [first]
    rfl

variable (i : Implementation text u sym name)

theorem Implementation.validSize : Bounded .weigh i.sample.packet := by
  change i.sample.packet.data.size < 2^64
  rw [i.sample.size i.valid]
  exact i.sample.count.toNat_lt

private theorem Sample.raw_eq (s : Sample) (h : s.count.toNat ≤ s.weights.size) :
    s.raw = flat (inputs .weigh s.packet) := by
  simp [Sample.raw,Sample.row,flat,inputs,Sample.packet,Array.toSubarray,Data.raw,Subarray.size,h]

theorem Implementation.issued :
    supply text u name sym [] = some (forward .weigh i.sample.packet).encode := by
  simp [supply,i.found,i.sample.raw_eq i.valid,guard,forward,Script.encode]

end Host

theorem Client.supplied {l : Port .weigh u sym s t} (h : Client l target)
    (i : Host.Implementation text u sym l.names.element) (enough : Enough u n) (bias : UInt64) :
    Borrowed.run u n (Host.supply text u l.names.element) target (l.names.entry .weigh) bias =
      some (answer s.worker bias (i.sample.result bias)) := by
  rw [← i.sample.formula i.valid]
  exact h.forwarded enough i.validSize _ i.issued bias

end Vive.C.Callback.Borrowed
