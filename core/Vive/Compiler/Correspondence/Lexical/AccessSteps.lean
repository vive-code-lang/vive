-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports
import Vive.Core.RepeatedStoreBounds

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

def fromLayout (l : ByteLayout) : Access := if l = .u8 then .element else .packed l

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
    have fits : ¬ i.toNat+ByteLayout.u8.bytes > b.length := by change ¬ i.toNat+1 > b.length; omega
    have small : ¬x > ByteLayout.u8.maxValue := by simp [UInt64.lt_iff_toNat_lt,max]; omega
    simp [runOp,view,idx,byte,fits,small,h.2.2,bind,Except.bind,pure,Except.pure]
    rfl
  · rename_i no
    by_cases ext : b.external
    · apply FieldSlice.store_refusal view idx byte
      simp only [ext,and_true] at no
      simp only [UInt64.lt_iff_toNat_lt,max,ByteLayout.bytes]
      omega
    · exact RepeatedStores.refused_immutable view idx byte ext

theorem readPacked_bound (h : readPacked b m index l = some x) : x ≤ l.maxValue := by
  unfold readPacked at h; split at h
  · cases h
    simp only [FieldSlice.pack_wordAt,Nat.toUInt64,UInt64.ofNat_toNat]
    exact CopyBytes.value_fits b m _ _
  · cases h

end Access

end Vive.Compiler.Correspondence.Lexical
