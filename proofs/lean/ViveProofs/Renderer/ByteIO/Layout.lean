-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FieldSlice
import ViveProofs.Renderer.ByteIO.Model

/-! Packed elements in the reference machine and the two C
    implementations of each supported width and byte order. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

export Vive.C.ByteIO (lanes layout)
export Vive.Core.ByteLayout (width valid_shift)

open Reference

theorem valid (h : lane ∈ (layout l).lanes) : lane.index < l.bytes ∧ lane.shift < 64 := by
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hit,valid_shift l (List.mem_range.mp hit)⟩

private theorem field (ok : Host.select host (layout l).alternative = some copy) :
    copy.width.bytes = l.bytes ∧ copy.order = l.bigEndian := by
  have alt := (selected ok).1
  cases l <;> simp [layout,Width.ofBytes?,ByteLayout.bytes] at alt <;>
    simp [← alt.1,alt.2,Width.bytes,ByteLayout.bytes]

theorem extent (l : ByteLayout) (host : Host) : (layout l).addresses host = List.range l.bytes := by
  unfold Program.addresses
  cases hit : host.select _ with
  | none => simp [layout,lanes,Function.comp_def]
  | some copy => rw [Option.elim_some,(field hit).1]

def fetch (v : ByteView) (m : Memory) (i k : Nat) := m.regions[v.region]![v.start+i+k]!

theorem assembled (l : ByteLayout) (v : ByteView) (m : Memory) (i : Nat) :
    assemble (lanes l) (fetch v m i) = v.wordAt m i l := by
  rw [CopyBytes.wordAt_eq, assemble, lanes, List.foldl_map]
  rfl

theorem region (view : Reference.ByteView) (mem : Reference.Memory) (i : Nat) (l : ByteLayout) :
    decode l.bigEndian
      (List.ofFn fun k : Fin l.bytes => mem.regions[view.region]![view.start + i + k.val]!) =
        (view.wordAt mem i l).toNat := by
  rw [←FieldSlice.pack_wordAt]
  unfold decode FieldSlice.regionOctets
  congr 1
  cases h : l.bigEndian
  · rfl
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [order,List.getElem_reverse]

theorem read_eq (l : ByteLayout) (host : Host) (v : ByteView) (m : Memory) (i : Nat) :
    (layout l).read host (fetch v m i) = v.wordAt m i l := by
  unfold Program.read
  cases hit : host.select _ with
  | none => exact assembled l v m i
  | some copy =>
    dsimp only
    rw [copy.load_eq (sample_length _),(field hit).1,(field hit).2]
    unfold sample fetch
    rw [region]
    exact UInt64.ofNat_toNat

def updates (l : ByteLayout) (value : UInt64) :=
  (List.range l.bytes).map fun i => (i, (value >>> (l.shiftAt i).toUInt64).toUInt8)

private theorem byte_at (l : ByteLayout) (value : UInt64) (h : i < l.bytes) :
    (value >>> (l.shiftAt i).toUInt64).toUInt8 =
      (value.toNat / 256^(if l.bigEndian then l.bytes-1-i else i)).toUInt8 := by
  have shift := valid_shift l h
  have exactNat : (l.shiftAt i).toUInt64.toNat = l.shiftAt i :=
    UInt64.toNat_ofNat_of_lt' (by change l.shiftAt i < 2^64; omega)
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,exactNat,Nat.mod_eq_of_lt shift,
    Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat']
  rw [ByteLayout.shiftAt,Nat.pow_mul]

theorem encoded (l : ByteLayout) (value : UInt64) :
    (encode l.bigEndian l.bytes value.toNat).zipIdx.map Prod.swap = updates l value := by
  unfold updates
  apply List.ext_getElem (by simp)
  intro i _ inRange
  have h : i < l.bytes := by simpa using inRange
  simp [encode_lane,byte_at l value h]

theorem write_eq (l : ByteLayout) (host : Host) (value : UInt64) : (layout l).write host value = updates l value := by
  unfold Program.write
  cases hit : host.select _ with
  | none => simp [layout,lanes,updates,Function.comp_def]
  | some copy =>
    dsimp only
    rw [copy.store_eq,(field hit).1,(field hit).2,encoded]

end ViveProofs.Renderer.ByteIO
