-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.WindowCall

/-! The access at a single byte, including a store that cannot represent
    its input or whose index is outside the view. -/
namespace Vive.Core.Reference.Library.Bytes.Access

structure Probe where
  policy : RunPolicy
  mem : Memory
  view : ByteView
  index : UInt64
  value : UInt64

def Probe.readable (x : Probe) := decide (x.index.toNat < x.view.length)
def Probe.storable (x : Probe) := decide (x.index.toNat < x.view.length ∧ x.value ≤ 255 ∧ x.view.external)
def Probe.prior (x : Probe) := (byte x.mem x.view x.index.toNat).toUInt64
def Probe.after (x : Probe) := write x.mem x.view x.index.toNat x.value.toUInt8

theorem narrow (fits : x ≤ (255 : UInt64)) : x.toUInt8.toUInt64 = x := by
  have := UInt64.le_iff_toNat_le.mp fits
  apply UInt64.toNat_inj.mp
  simp at this ⊢
  omega

theorem Probe.load (x : Probe) (view : readByteView slots source = .ok x.view)
    (idx : readArg slots arg = .ok x.index) :
    runOp x.policy slots x.mem (.byteLoad dst source arg .u8) =
      .ok ⟨x.readable, if x.readable then slots.set! dst (word x.prior) else slots, x.mem⟩ := by
  by_cases h : x.index.toNat < x.view.length
  · have room : ¬x.index.toNat + ByteLayout.u8.bytes > x.view.length := by change ¬ _ + 1 > _; omega
    simp [runOp,view,idx,room,load_byte,bind,Except.bind,pure,Except.pure,readable,prior,h]
  · have miss : x.index.toNat + ByteLayout.u8.bytes > x.view.length := by change _ + 1 > _; omega
    simp [runOp,view,idx,miss,bind,Except.bind,pure,Except.pure,readable,h]

theorem Probe.store (x : Probe) (view : readByteView slots dst = .ok x.view)
    (idx : readArg slots arg = .ok x.index) (val : readArg slots src = .ok x.value) :
    runOp x.policy slots x.mem (.byteStore dst arg src .u8) =
      .ok ⟨x.storable, slots, if x.storable then x.after else x.mem⟩ := by
  by_cases ext : x.view.external
  case neg =>
    rw [RepeatedStores.refused_immutable view idx val ext]
    simp [storable,ext]
  by_cases h : x.index.toNat < x.view.length ∧ x.value ≤ 255
  · have room : x.index.toNat + ByteLayout.u8.bytes ≤ x.view.length := by change _ + 1 ≤ _; omega
    simpa [storable,ext,h,after,write,narrow h.2] using
      RepeatedStores.run_store_field (policy := x.policy) (m := x.mem) view idx val room h.2 ext
  · have reject : (decide (x.index.toNat + ByteLayout.u8.bytes > x.view.length) ||
        decide (x.value > ByteLayout.u8.maxValue)) = true := by
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      by_cases bounds : x.index.toNat < x.view.length
      · right
        exact UInt64.not_le.mp (fun good => h ⟨bounds,good⟩)
      · left
        change _ + 1 > _
        omega
    simp only [runOp,view,idx,val,bind,Except.bind,reject,storable,ext,and_true,Bool.true_or,decide_eq_false h,Bool.false_eq_true,
      ↓reduceIte,pure,Except.pure]

theorem Probe.edited (x : Probe) (backed : Interleaving.valid x.mem x.view) (written : x.storable) :
    Edited x.view x.mem x.after (fun i => if i = x.index.toNat then x.value.toUInt8 else byte x.mem x.view i) :=
  (Edited.same ..).write backed (of_decide_eq_true written).1 _ (of_decide_eq_true written).2.2

theorem byte_cell (parent : ByteView) (m : Memory) (j : Nat) : byte m (parent.cell j) 0 = byte m parent j := rfl

theorem write_cell (parent : ByteView) (m : Memory) (j : Nat) (b : UInt8) :
    write m (parent.cell j) 0 b = write m parent j b := rfl

end Vive.Core.Reference.Library.Bytes.Access
