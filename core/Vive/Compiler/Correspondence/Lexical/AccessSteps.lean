-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports
import Vive.Core.CopyBytes.Access

/-! Primitive steps for a supplied view. A packed read decodes the
    ordered octets mathematically. A store changes exactly the selected
    byte on success and retains the previous memory on refusal. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Access

def save (dst : Option Nat) (answer : Option Packet) (slots : Slots) : Slots :=
  match dst,answer with
  | some i,some (w::_) => slots.set! i (some (.word w))
  | _,_ => slots

def effect (out : EffectResult) (dst : Option Nat) (slots : Slots) : Effect :=
  ⟨out.1.isSome,save dst out.1 slots,out.2⟩

theorem length_step (val : liveAt slots src = .ok d.encode) :
    runOp policy slots mem (.len dst src) = .ok (effect (apply .length d mem []) (some dst) slots) := by
  cases d <;> simp [runOp,readLength,val,apply,Borrow.encode,Borrow.size,effect,save,bind,Except.bind,pure,Except.pure]

theorem word_step (val : liveAt slots src = .ok (.span xs)) (idx : readArg slots arg = .ok i) :
    runOp policy slots mem (.load dst src arg) = .ok (effect (apply .element (.words xs) mem [i]) (some dst) slots) := by
  cases read : xs[i.toNat]? <;>
    simp [runOp,readWords,val,idx,read,apply,effect,save,bind,Except.bind,pure,Except.pure]

@[simp] theorem selected : apply (fromLayout l) (.bytes b) m [i] = (Packet.atom (readPacked b m i l),m) := by
  unfold fromLayout; split <;> simp_all [apply]

theorem byte_step (val : liveAt slots src = .ok (.byteView b)) (idx : readArg slots arg = .ok i) :
    runOp policy slots mem (.byteLoad dst src arg l) =
      .ok (effect (apply (fromLayout l) (.bytes b) mem [i]) (some dst) slots) := by
  have view : readByteView slots src = .ok b := by simp [readByteView,val,bind,Except.bind,pure,Except.pure]
  rw [FieldSlice.load_region view idx,selected]
  unfold readPacked; split <;> rfl

theorem store_step (val : liveAt slots src = .ok (.byteView b))
    (idx : readArg slots arg = .ok i) (byte : readArg slots value = .ok x) :
    runOp policy slots mem (.byteStore src arg value .u8) = .ok (effect (apply .store (.bytes b) mem [i,x]) none slots) := by
  have view : readByteView slots src = .ok b := by simp [readByteView,val,bind,Except.bind,pure,Except.pure]
  have max : ByteLayout.u8.maxValue.toNat = 255 := by decide
  rw [apply,writeByte]
  split
  · rename_i h
    have small : x ≤ ByteLayout.u8.maxValue := by rw [UInt64.le_iff_toNat_le,max]; omega
    rw [RepeatedStores.run_store_field (layout := .u8) view idx byte h.1 small h.2.2]
    rfl
  · rename_i no
    apply RepeatedStores.refused_field view idx byte
    rintro ⟨room,small,ext⟩
    apply no
    change i.toNat + 1 ≤ b.length at room
    rw [UInt64.le_iff_toNat_le,max] at small
    exact ⟨by omega,by omega,ext⟩

theorem readPacked_bound (h : readPacked b m index l = some x) : x ≤ l.maxValue := by
  unfold readPacked at h; split at h
  · cases h
    simp only [FieldSlice.pack_wordAt,Nat.toUInt64,UInt64.ofNat_toNat]
    exact CopyBytes.value_fits b m _ _
  · cases h

end Access

end Vive.Compiler.Correspondence.Lexical
