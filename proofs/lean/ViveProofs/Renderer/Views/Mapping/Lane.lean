-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Choose
import ViveProofs.Renderer.Views.Mapping.Commit

/-! A byte-aligned shift strictly below the field width identifies
    a single source byte. Its index reverses for big-endian fields.
    The aligned transfer can therefore load that byte directly. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Core.Reference (Memory ByteView)
variable {n : Nat} {rev : Bool} {y : UInt64} {l : Core.ByteLayout}
variable {m : Memory} {src dst : ByteView} {p : Plan} {i : Nat} {j : Job}

private theorem mask7 (y : UInt64) : (y &&& 7).toNat = y.toNat % 8 := by
  rw [UInt64.toNat_and,show (7 : UInt64).toNat = 2^3-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]

private theorem bits (y : UInt64) : (y >>> 3).toNat = y.toNat/8 := by
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  rfl

abbrev slotFor := C.Views.Mapping.position

theorem index (valid : (Shortcut.lane l.bytes l.bigEndian).test y) :
    let slot := slotFor l.bytes l.bigEndian y
    slot < l.bytes ∧ l.shiftAt slot = y.toNat := by
  obtain ⟨align,high⟩ := Bool.and_eq_true_iff.mp valid
  have low := congrArg UInt64.toNat (beq_iff_eq.mp align)
  rw [mask7] at low
  change y.toNat % 8 = 0 at low
  have limit : y.toNat < l.bytes*8 := of_decide_eq_true high
  simp only [slotFor,C.Views.Mapping.position,Core.ByteLayout.shiftAt,bits]
  cases l.bigEndian <;> simp <;> omega

theorem selectedRead (valid : (Shortcut.lane l.bytes l.bigEndian).test y) :
    pickByte (src.wordAt m i l) y = (Core.Reference.Library.Bytes.byte m src (i + slotFor l.bytes l.bigEndian y)).toUInt64 := by
  obtain ⟨small,shift⟩ := index valid
  have kept := Core.CopyBytes.lane_roundtrip src m i _ l small
  have key : y.toNat.toUInt64 = y := by simp
  rw [shift,key] at kept
  have room := ByteIO.valid_shift l small
  rw [shift] at room
  have mod_ := smallShift room
  rw [key] at mod_
  unfold pickByte right
  rw [mod_,kept]
  simp only [Core.Reference.Library.Bytes.byte,Nat.add_assoc]

theorem picked (b : Bounds p j src dst) (span : Window j src dst m) (more : i < j.size p)
    (fitted : (Shortcut.lane n rev).fitted p) (valid : (Shortcut.lane n rev).test y) :
    ∃ byte, j.input.load? m.regions (i*n+slotFor n rev y).toUInt64 = some byte ∧
      j.output.store? m.regions i.toUInt64 byte = some (written p dst m i (pickByte (wordAt p src m i) y)).regions := by
  obtain ⟨rfl,rfl,out⟩ := fitted
  have iword := b.fitsRead more
  let at_ := lo p i + slotFor p.source.bytes p.source.bigEndian y
  have room := (index valid).1
  have source : at_ < src.length := by omega
  have round := offset span.source (Nat.le_of_lt source)
  have pos : i*p.source.bytes+slotFor p.source.bytes p.source.bigEndian y = at_ := by unfold at_ lo; rw [b.read]
  have hsize : hi p i = i := by simp [hi,←b.written,out,Core.ByteLayout.bytes]
  have room' := b.fitsWrite more
  rw [hsize,out] at room'
  have dest : i < dst.length := room'
  have round' := offset span.dest (Nat.le_of_lt dest)
  let byte := Core.Reference.Library.Bytes.byte m src at_
  have load := span.source.read (span.input.nonempty source) (by rw [round]; assumption : at_.toUInt64.toNat < src.length)
  have store := span.dest.store (span.output.nonempty dest) (by rw [round']; assumption : i.toUInt64.toNat < dst.length) byte
  rw [round] at load
  rw [round'] at store
  refine ⟨byte,pos ▸ load,?_⟩
  unfold written wordAt
  rw [hsize,out,selectedRead valid]
  exact store

end ViveProofs.Renderer.Views.Mapping
