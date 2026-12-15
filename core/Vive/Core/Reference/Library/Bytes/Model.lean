-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Reference.Library.Execution

/-! Byte-level postconditions for operations on a borrowed window.
    Edits preserve all other regions, allocations, receipts and bytes. -/
namespace Vive.Core.Reference.Library.Bytes
open Interleaving (valid covers Confined)

abbrev view (v : ByteView) : Option Value := some (.byteView v)
abbrev sized (v : ByteView) := v.length < UInt64.size

def Backed (m : Memory) (v : ByteView) := v.length=0 ∨ valid m v
theorem Backed.nonempty (h : Backed m v) (inside : i<v.length) : valid m v :=
  h.resolve_left (fun e => by rw [e] at inside; contradiction)

def byte (m : Memory) (v : ByteView) (i : Nat) := m.regions[v.region]![v.start+i]!
def write (m : Memory) (v : ByteView) (i : Nat) (b : UInt8) :=
  RepeatedStores.writeField v m i b.toUInt64 .u8

theorem load_byte (v : ByteView) (m : Memory) (i : Nat) :
    v.wordAt m i .u8 = (byte m v i).toUInt64 := by
  simp [ByteView.wordAt,ByteLayout.bytes,ByteLayout.shiftAt,byte,Id.run]

theorem load (size : sized v) (h : i < v.length) (source : readByteView s src = .ok v)
    (index : readArg s arg = .ok i.toUInt64) :
    runOp policy s m (.byteLoad dst src arg .u8) =
      .ok ⟨true,s.set! dst (word (byte m v i).toUInt64),m⟩ := by
  have toNat : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (by unfold sized at size; omega)
  have range : ¬i + ByteLayout.u8.bytes > v.length := by change ¬ i + 1 > v.length; omega
  simp [runOp,source,index,toNat,range,load_byte,bind,Except.bind,pure,Except.pure]

theorem byte_fits (b : UInt8) : b.toUInt64 ≤ 255 := by
  apply UInt64.le_iff_toNat_le.mpr
  have := UInt8.toNat_lt b
  simp
  omega

theorem store (size : sized v) (h : i < v.length) (source : readByteView s dst = .ok v)
    (index : readArg s arg = .ok i.toUInt64) (value : readArg s x = .ok b.toUInt64) (ext : v.external) :
    runOp policy s m (.byteStore dst arg x .u8) = .ok ⟨true,s,write m v i b⟩ := by
  have toNat : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (by unfold sized at size; omega)
  have room : i.toUInt64.toNat + ByteLayout.u8.bytes ≤ v.length := by
    rw [toNat]; change i + 1 ≤ _; omega
  have fits : b.toUInt64 ≤ ByteLayout.u8.maxValue := byte_fits b
  simpa only [write,toNat] using RepeatedStores.run_store_field (policy := policy) (m := m)
    source index value room fits ext

theorem confined (h : valid m v) (i : Nat) (hit : i < v.length) (b : UInt8) :
    Confined (covers v) m (write m v i b) :=
  Interleaving.field v h (by change i + 1 ≤ _; omega)

theorem data_read (data : ByteArray) (i : Nat) : data[i]! = data.data[i]! :=
  CopyBytes.data_read data i

def fieldByte (l : ByteLayout) (x : UInt64) (k : Nat) := (x >>> (l.shiftAt k).toUInt64).toUInt8

theorem field_after (h : valid m v) (room : i+l.bytes ≤ v.length) (ext : v.external) (x : UInt64) (j : Nat) :
    byte (RepeatedStores.writeField v m i x l) v j =
      if i ≤ j ∧ j < i+l.bytes then fieldByte l x (j-i) else byte m v j := by
  let data := m.regions[v.region]!
  have size : v.start+v.length ≤ data.size := h.2.1
  change (v.region.set m.regions (CopyBytes.writeBytes data (v.start+i) (fieldByte l x) l.bytes))[v.region]![v.start+j]! = _
  rw [ByteRegion.set_self h.1 ext]
  split
  · rw [show v.start+j = v.start+i+(j-i) by omega]
    exact CopyBytes.write_lane _ (by omega) (by omega)
  · exact CopyBytes.write_outside _ _ (by omega)

theorem byte_after (h : valid m v) (hit : i < v.length) (ext : v.external) (b : UInt8) (j : Nat) :
    byte (write m v i b) v j = if j = i then b else byte m v j := by
  rw [write,field_after h (show i+1 ≤ v.length by omega) ext]
  have single : (i ≤ j ∧ j < i+1) ↔ j=i := by omega
  simp only [ByteLayout.bytes,single]
  split
  · subst j; simp [fieldByte,ByteLayout.shiftAt,ByteLayout.bytes]
  · rfl

structure Edited (v : ByteView) (before after : Memory) (contents : Nat → UInt8) : Prop where
  confined : Confined (covers v) before after
  atIndex : ∀ i < v.length, byte after v i = contents i

theorem Edited.same (v : ByteView) (m : Memory) : Edited v m m (byte m v) :=
  ⟨.refl,fun _ _ => rfl⟩

theorem Edited.agrees (h : Edited v m n f) (eq : ∀ i < v.length, f i = g i) : Edited v m n g :=
  ⟨h.confined,fun i hi => (h.atIndex i hi).trans (eq i hi)⟩

theorem Edited.field (h : Edited v m n f) (backed : valid m v) (room : i+l.bytes ≤ v.length)
    (ext : v.external) (x : UInt64) :
    Edited v m (RepeatedStores.writeField v n i x l)
      (fun j => if i ≤ j ∧ j < i+l.bytes then fieldByte l x (j-i) else f j) := by
  have ok := h.confined.valid backed
  refine ⟨h.confined.trans (Interleaving.field v ok room),fun j hj => ?_⟩
  rw [field_after ok room ext, h.atIndex j hj]

theorem Edited.write (h : Edited v m n f) (backed : valid m v) (hit : i < v.length) (b : UInt8) (ext : v.external) :
    Edited v m (Bytes.write n v i b) (fun j => if j = i then b else f j) := by
  have ok := h.confined.valid backed
  refine ⟨h.confined.trans (Bytes.confined ok _ hit b),fun j hj => ?_⟩
  rw [byte_after ok hit ext, h.atIndex j hj]

/-- Byte equality throughout the edited view together with the
    outside-frame condition determines the entire final memory. -/
theorem Edited.unchanged (h : Edited v m n (byte m v)) : n = m := by
  have same (r : ByteRegion) : n.regions[r]!.data = m.regions[r]!.data := by
    apply Array.ext (h.confined.extent r)
    intro i hn hm
    by_cases hit : covers v r i
    · obtain ⟨rfl,lo,hi⟩ := hit
      have value := h.atIndex (i-v.start) (by omega)
      unfold byte at value
      rw [show v.start+(i-v.start) = i by omega,data_read,data_read,
        getElem!_pos n.regions[v.region]!.data i hn,getElem!_pos m.regions[v.region]!.data i hm] at value
      exact value
    · have eq := h.confined.outside r i hit
      rw [getElem?_pos n.regions[r]!.data i hn,getElem?_pos m.regions[r]!.data i hm] at eq
      exact Option.some.inj eq
  have eq : n.regions = m.regions := by
    apply Array.ext h.confined.count
    intro r hn hm
    have data := same (.stored r)
    simp only [ByteRegion.get_stored] at data
    rw [getElem!_pos n.regions r hn, getElem!_pos m.regions r hm] at data
    exact congrArg ByteArray.mk data
  rw [h.confined.frame,eq]

theorem Edited.empty (h : Edited v m n f) (zero : v.length = 0) : n = m :=
  (h.agrees (by intro i hi; omega)).unchanged

end Vive.Core.Reference.Library.Bytes
