-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Execution
import Vive.Core.Reference.Library.VisitLines.Scanner

/-! Prove that each byte and pointer used by the C loop is defined. The cursor and the range count have exact natural-number interpretations throughout all iterations, including the final element of a size_t-sized input. -/
namespace Vive.C.Callback.Lines

open Views (Descriptor Heap)
open Core.Reference (ByteView)
open Core.Reference.Library.VisitLines (Bytes lf Window)

def address (v : ByteView) : Pointer := v.region.stored?.map fun r => ⟨r,v.start⟩

def input (v : ByteView) : Data Pointer := .view (address v) v.length

structure Reads (heap : Heap) (d : Descriptor) (v : ByteView) (xs : Bytes) : Prop where
  size : d.len.toNat = xs.length
  nonempty : xs ≠ [] → ∃ r, v.region = .stored r ∧ d.data = some ⟨r,v.start⟩
  fetch : ∀ i : UInt64, i < d.len → d.load? heap i = xs[i.toNat]?

private theorem one (x : UInt64) (h : x.toNat+1 < 2^64) : (x+1).toNat = x.toNat+1 := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem succ_val (bound : i < len) : (i+1 : UInt64).toNat = i.toNat+1 := by
  apply one
  have high := UInt64.toNat_lt len
  have low := UInt64.lt_iff_toNat_lt.mp bound
  omega

theorem count_val (lo : start ≤ pos) (hi : pos < len) :
    (pos-start+1 : UInt64).toNat = pos.toNat-start.toNat+1 := by
  rw [one,UInt64.toNat_sub_of_le _ _ lo]
  rw [UInt64.toNat_sub_of_le _ _ lo]
  have high := UInt64.toNat_lt len
  have low := UInt64.lt_iff_toNat_lt.mp hi
  omega

def spot (v : ByteView) (start pos : UInt64) (b : UInt8) (tail : Bytes) : Choice :=
  if b = lf then .submit (flat [input ((Window.mk start.toNat (pos.toNat-start.toNat) true).view v)])
  else if tail.isEmpty then .submit (flat [input ((Window.mk start.toNat (pos.toNat-start.toNat+1) false).view v)])
  else .skip

variable {pos start : UInt64}

theorem Reads.inside (agree : Reads heap d v bytes) (h : bytes.drop pos.toNat = b::tail) : pos < d.len := by
  have len := congrArg List.length h
  simp only [List.length_drop,List.length_cons] at len
  have size := agree.size
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

theorem Reads.select (agree : Reads heap d v bytes) (ordered : start ≤ pos) (h : bytes.drop pos.toNat = b::tail) :
    (canonical marker).pick heap d start pos = some (spot v start pos b tail) := by
  have bound := agree.inside h
  have index : bytes[pos.toNat]? = some b := by
    have z : (bytes.drop pos.toNat)[0]? = some b := by rw [h]; rfl
    rw [List.getElem?_drop] at z
    exact z
  have fetched := (agree.fetch _ bound).trans index
  obtain ⟨r,region,base⟩ := agree.nonempty (by intro e; simp [e] at h)
  have ptr : d.at? start = some ⟨r,v.start+start.toNat⟩ := by
    rw [Descriptor.at?,base]
    rfl
  have last_ : (pos+1 = d.len) ↔ tail = [] := by
    have len := congrArg List.length h
    simp only [List.length_drop,List.length_cons] at len
    rw [←UInt64.toNat_inj,succ_val bound,agree.size,←List.length_eq_zero_iff]
    omega
  have top : ¬ pos ≥ d.len := by
    simp only [UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at *
    omega
  unfold spot
  by_cases line : b = lf
  · simp [-UInt64.toNat_add,Loop.pick,canonical,top,fetched,ptr,line,lf,flat,input,address,region,Core.Reference.ByteRegion.stored?,Window.view,Data.raw,UInt64.toNat_sub_of_le _ _ ordered]
  have ne : (b != 10) = true := bne_iff_ne.mpr line
  by_cases end_ : tail = []
  · simp [-UInt64.toNat_add,Loop.pick,canonical,top,fetched,ptr,ne,line,last_.mpr end_,end_,flat,input,address,region,Core.Reference.ByteRegion.stored?,Window.view,Data.raw,count_val ordered bound]
  · have cont : (pos+1 != d.len) = true := bne_iff_ne.mpr (mt last_.mp end_)
    simp [Loop.pick,canonical,top,fetched,ne,line,cont,List.isEmpty_iff,end_]

end Vive.C.Callback.Lines
