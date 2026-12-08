-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Element
import Vive.Core.RepeatedStoreBounds
import Vive.Core.CopyMemory

/-! Relate parsed C element operations to the reference machine
    and locate every accessed address in the live backing region. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

open Reference

def commit (m : Memory) (v : ByteView) (i : Nat) (ops : List (Nat × UInt8)) : Memory :=
  let data := ops.foldl (fun (data : ByteArray) p => data.set! (v.start+i+p.1) p.2) m.regions[v.region]!
  {m with regions := v.region.set m.regions data}

private theorem field_bytes (initial : ByteArray) (base count : Nat) (byte : Nat → UInt8) :
    (List.range count).foldl (fun data pos => data.set! (base+pos) (byte pos)) initial =
      CopyBytes.writeBytes initial base byte count := by
  induction count with
  | zero => rfl
  | succ k ih => simp [List.range_succ,List.foldl_append,CopyBytes.writeBytes,ih]

theorem field_eq (m : Memory) (v : ByteView) (i : Nat) (l : ByteLayout) (word : UInt64) :
    commit m v i (updates l word) = RepeatedStores.writeField v m i word l := by
  simp only [commit,updates,List.foldl_map,field_bytes,RepeatedStores.writeField]

/-- One of these indices is used for each physical byte, for both
    scalar and memcpy implementations. Every shift is defined in C. -/
def Safe (code : Program) (host : Host) (v : ByteView) (m : Memory) (i : Nat) :=
  v.region.valid m.regions ∧
    (∀ lane ∈ code.lanes, lane.shift < 64) ∧
    ∀ k ∈ code.addresses host, i+k < v.length ∧ v.start+i+k < m.regions[v.region]!.size

theorem safe (backed : CopyBytes.Backed m v) (fits : i + l.bytes ≤ v.length) :
    Safe (layout l) host v m i := by
  refine ⟨backed.region,fun _ lane => (valid lane).2,?_⟩
  intro k member
  rw [extent] at member
  have := List.mem_range.mp member
  have := backed.extent
  omega

theorem reference_load (v_ : readByteView s src = .ok v) (at_ : readArg s idx = .ok pos)
    (fits : pos.toNat + l.bytes ≤ v.length) :
    runOp policy s m (.byteLoad dst src idx l) = .ok ⟨true,s.set! dst (some (.word (v.wordAt m pos.toNat l))),m⟩ := by
  rw [FieldSlice.load_region v_ at_, if_pos fits,FieldSlice.pack_wordAt]
  simp

/-- The checked load and the actual C lines carry the same unsigned
    result when the whole field lies within the descriptor. -/
theorem load (host : Host) (addr : String) (v_ : readByteView s src = .ok v) (at_ : readArg s idx = .ok pos)
    (backed : CopyBytes.Backed m v) (fits : pos.toNat + l.bytes ≤ v.length) :
    ∃ code, parseElement .load addr (Native.readElement l addr) = some code ∧
      Safe code host v m pos.toNat ∧
      runOp policy s m (.byteLoad dst src idx l) =
        .ok ⟨true,s.set! dst (some (.word (code.read host (fetch v m pos.toNat)))),m⟩ := by
  refine ⟨_,parse_read ..,safe backed fits,?_⟩
  rw [read_eq]
  exact reference_load v_ at_ fits

/-- The C path commits the same complete memory update, including
    all bytes of other regions and all bytes outside the field. -/
theorem store (host : Host) (addr : String) (v_ : readByteView s dst = .ok v)
    (at_ : readArg s idx = .ok pos) (value : readArg s arg = .ok word)
    (backed : CopyBytes.Backed m v) (fits : pos.toNat + l.bytes ≤ v.length) (small : word ≤ l.maxValue) (external : v.external) :
    ∃ code, parseElement .store addr (Native.writeElement l addr) = some code ∧
      Safe code host v m pos.toNat ∧
      runOp policy s m (.byteStore dst idx arg l) =
        .ok ⟨true,s,commit m v pos.toNat (code.write host word)⟩ := by
  refine ⟨_,parse_write ..,safe backed fits,?_⟩
  rw [write_eq,field_eq]
  exact RepeatedStores.run_store_field v_ at_ value fits small external

end ViveProofs.Renderer.ByteIO
