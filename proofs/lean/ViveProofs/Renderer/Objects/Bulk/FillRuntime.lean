-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Fill
import ViveProofs.Renderer.Copying.Range
import ViveProofs.Renderer.Objects.Bulk.Geometry
import Vive.C.Objects.Bulk.Fill

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Native C.Objects C.Objects.Bulk
open Reference.ObjectCodec
variable {j : Job} {s : ObjectShape} {m : C.Objects.Memory} {g : Guard} {b : UInt8}

/-- Both compile-time choices give the same branch and byte interval as
    the parsed gate. The source is the fully initialized typed temporary. -/
theorem linked_fill (gate : C.Copying.FillChecked header) (builtin fold : Bool)
    (positive : 0 < j.width) (data : C.Copying.Bytes UInt8)
    (init : ∀ i < j.width, fetch buf i (data i)) :
    (C.Copying.readFill builtin header).bind (fun has =>
      C.Copying.tryFill has fold (2^64-1) j.dst.length.toNat j.first.toNat j.stop.toNat j.width data) =
      (j.fillByte (builtin && fold) buf).map (fun byte => (j.first.toNat*j.width,j.size,byte)) := by
  have same i (lt : i < j.width) := (fetch_iff.mp (init i lt)).2
  have eq : (List.range j.width).all (fun i => data i == data 0) =
      (List.range j.width).all (fun i => buf[i]! == buf[0]!) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq,same 0 positive]
    exact ⟨fun h i lt => (same i lt).trans (h i lt),
      fun h i lt => (same i lt).symm.trans (h i lt)⟩
  rw [gate builtin]
  simp only [Option.bind_some,C.Copying.tryFill,Copying.color_eq,Job.fillByte]
  rw [eq,←same 0 positive]
  by_cases fit : C.Copying.fits (2^64-1) j.dst.length.toNat j.dst.length.toNat j.first.toNat j.stop.toNat j.width
  · obtain ⟨step,_,_,bound⟩ := (Copying.fits_iff positive).mp fit
    have off := Nat.mul_le_mul_right j.width (Nat.le_of_lt step)
    have len := Nat.mul_le_mul_right j.width (Nat.sub_le j.stop.toNat j.first.toNat)
    have o : j.first.toNat*j.width < 2^64 := by omega
    have n : (j.stop.toNat-j.first.toNat)*j.width < 2^64 := by omega
    simp only [fit,guard,if_true,pure,bind,Option.bind]
    by_cases test : (builtin && fold && (List.range j.width).all (fun i => buf[i]! == buf[0]!)) = true
    · simp [test,Job.size,Job.count,Nat.mod_eq_of_lt o,Nat.mod_eq_of_lt n]
    · simp [test]
  · simp [fit,guard]; rfl

/-- Every destination byte matches memset, including the frame outside
    the interval. This also applies to an empty prefix. -/
theorem fill_output (h : j.FillFits m) (le : k ≤ j.count) :
    ((j.fill m b k)[j.dst.region]!).data[i]? =
      if Copying.Inside (k*j.width) (j.pos j.dst) i then some b else (m[j.dst.region]!).data[i]? := by
  have saved : (j.fill m b k)[j.dst.region]! = j.fillOutput m b k := by
    simp [Job.fill,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h.target.region]
  rw [saved,Job.fillOutput]
  split
  · rename_i inside
    obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le inside.1
    unfold Copying.Inside at inside
    have := h.target.room
    have upto : k*j.width ≤ j.size := Nat.mul_le_mul_right _ le
    have size : (j.repeated b).size = j.size := by simp [Job.repeated,ByteArray.size]
    rw [memcpy_in (by omega) (by omega) (by omega)]
    simp [Job.repeated,show off < j.size by omega]
  · exact memcpy_out (by assumption)

end ViveProofs.Renderer.Objects.Bulk
