-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Correspondence

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (View Inputs)
open ScalarC (Homes)
variable {h : Homes} {slots : Slots} {m : Memory} {v : View} {s : ObjectShape} {i : UInt64}

def bytes (m : Memory) (v : View) := m.regions[v.region]!

def sample (m : Memory) (v : View) (s : ObjectShape) (i : UInt64) :=
  readObject s (bytes m v) (address s (logical v) i.toNat)

theorem accepts (ok : Printable s) (live : Resident m v s.layout.size) (inside : i < v.length) :
    ValueAt s m (logical v) i.toNat x ↔ sample m v s i = some x := by
  have fit : i.toNat < (logical v).length := UInt64.lt_iff_toNat_lt.mp inside
  simp only [ValueAt,fit,true_and]
  exact (decode_iff ok.1 (live.room inside)).symm

private theorem miss (out : i ≥ v.length) : ¬∃ x, ValueAt s m (logical v) i.toNat x := by
  have := UInt64.le_iff_toNat_le.mp out
  rintro ⟨_,h,_⟩
  change i.toNat < v.length.toNat at h
  omega

theorem outside (out : ¬i ≥ v.length) : i < v.length := UInt64.lt_iff_toNat_lt.mpr (by
  rw [GE.ge,UInt64.le_iff_toNat_le] at out
  omega)

def loaded (whole : Bool) (s : ObjectShape) (m : Memory) (v : View) (i : UInt64) (scratch : Nat → UInt8) :=
  temporary whole s (bytes m v) (address s (logical v) i.toNat) scratch

theorem pull (ok : Printable s) (live : Resident m v s.layout.size) (out : ¬i ≥ v.length) :
    C.Objects.read (α := Value) m.regions target v i s.layout.size (copies whole s) (block s).checks yes no scratch =
      some (if (sample m v s i).isSome then C.Objects.assign m.regions yes target (.inline (loaded whole s m v i scratch))
        else C.Objects.refuse m.regions no) := by
  have hit := outside out
  have room := live.room hit
  have ok_ := checks_exec (src := loaded whole s m v i scratch) (from_ := 0) ok (by simp [loaded])
  have same := temporary_decode (whole := whole) (scratch := scratch) ok.1 room
  simp only [loaded,bytes,same] at ok_
  simp only [C.Objects.read,if_neg out,live.region,bind,pure,Option.bind,live.position hit,
    temporary_exec ok.1 room,ok_,sample,bytes,loaded]
  split <;> rfl

theorem read (place : h.place dst = some target) (ok : Printable s) (live : Resident m v s.layout.size)
    (src : readByteView slots a = .ok (logical v)) (idx : readArg slots arg = .ok i) :
    Paired policy h yes no slots m (.read dst a arg s)
      (C.Objects.read m.regions target v i s.layout.size (copies whole s) (block s).checks yes no scratch) := by
  have ref (out) := reading (policy := policy) (dst := dst) (out := out) ok.1 live.valid src idx
  by_cases block_ : i ≥ v.length
  · refine ⟨_,_,(ref _).mpr (.inr ⟨miss block_,rfl⟩),?_,.refused⟩
    simp [C.Objects.read,block_]
  rw [pull ok live block_]
  have hit := outside block_
  cases sel : sample m v s i with
  | none =>
    have no_ : ¬∃ x, ValueAt s m (logical v) i.toNat x := by simp [accepts ok live hit,sel]
    exact ⟨_,_,(ref _).mpr (.inr ⟨no_,rfl⟩),rfl,.refused⟩
  | some x =>
    have exists_ := (accepts ok live hit).mpr sel
    have present : Stored (loaded whole s m v i scratch) s 0 x := by
      apply representation ok.1 (by simp [loaded])
      exact (temporary_decode ok.1 (live.room hit)).trans sel
    refine ⟨_,_,(ref _).mpr (.inl ⟨x,exists_,rfl⟩),rfl,.publish place (.loaded ?_ present)⟩
    simp [loaded]

theorem scan {pr : ObjectShape.Projection} (ok : Printable pr.parent)
    (live : Resident m v pr.parent.layout.size) (out : ¬i ≥ v.length) :
    C.Objects.project (α := Value) m.regions target v i pr.parent.layout.size (block pr.parent).checks pr.offset pr.count yes no =
      some (if (sample m v pr.parent i).isSome then
        C.Objects.assign m.regions yes target (.descriptor (v.project i pr.parent.layout.size pr.offset pr.count))
        else C.Objects.refuse m.regions no) := by
  have hit := outside out
  have valid_ := checks_exec ok (live.room hit)
  change _ = some (sample m v pr.parent i).isSome at valid_
  simp only [C.Objects.project,if_neg out,live.region,bind,pure,Option.bind,live.position hit,valid_]
  split <;> rfl

theorem project {pr : ObjectShape.Projection} (place : h.place dst = some target)
    (ok : Printable pr.parent) (window : Subview pr) (live : Resident m v pr.parent.layout.size)
    (src : readByteView slots a = .ok (logical v)) (idx : readArg slots arg = .ok i) :
    Paired policy h yes no slots m (.project dst a arg pr)
      (C.Objects.project m.regions target v i pr.parent.layout.size (block pr.parent).checks pr.offset pr.count yes no) := by
  have ref (out) := projecting (pr := pr) (policy := policy) (dst := dst) (out := out) ok.1 live.valid src idx
  by_cases block_ : i ≥ v.length
  · refine ⟨_,_,(ref _).mpr (.inr ⟨miss block_,rfl⟩),?_,.refused⟩
    simp [C.Objects.project,block_]
  have hit := outside block_
  rw [scan ok live block_]
  cases sel : sample m v pr.parent i with
  | none =>
    have no_ : ¬∃ x, ValueAt pr.parent m (logical v) i.toNat x := by simp [accepts ok live hit,sel]
    exact ⟨_,_,(ref _).mpr (.inr ⟨no_,rfl⟩),rfl,.refused⟩
  | some x =>
    have exists_ := (accepts ok live hit).mpr sel
    have off : pr.offset ≤ pr.parent.layout.size := by have := window.2; omega
    have addr := live.project off window.1 hit
    refine ⟨_,_,(ref _).mpr (.inl ⟨x,exists_,rfl⟩),rfl,?_⟩
    rw [←addr]
    exact .publish place .projected

end Vive.Core.Native.ObjectC
