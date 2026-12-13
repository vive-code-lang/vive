-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.IndexedBuffer

/-! A physical map cursor lends two fields of the first occupied bucket. -/
namespace Vive.Core.Reference.Library.MapScan
open Adapter

structure Pair where
  hash : UInt64
  key : Value
  value : Value
def Pair.bucket (x : Pair) : Value := .record [.word x.hash,x.key,x.value]
structure Table where
  entries : Array (Option Pair)
  mask : UInt64
  fits : entries.size < UInt64.size
def Table.width (t : Table) := t.entries.size
def Table.len (t : Table) := (t.entries.toList.filterMap id).length
def Table.cells (t : Table) := t.entries.map (Option.map Pair.bucket)
def Table.row (t : Table) := Value.indexed t.len t.cells
def Table.owner (t : Table) := Value.record [t.row,.word t.mask]
def Table.item (t : Table) (i : Nat) := t.entries[i]?.join
theorem Table.at (t : Table) (i : Nat) : t.cells[i]?.join = (t.item i).map Pair.bucket := by
  simp only [cells,Array.getElem?_map,item]; cases t.entries[i]? <;> rfl

structure Request where
  t : Table
  start : UInt64
  policy : RunPolicy
  mem : Memory
def Request.pos (x : Request) := IndexedBuffer.findOccupied x.t.cells x.start.toNat x.t.width
def Request.hit (x : Request) := x.t.item x.pos
def Request.stop (x : Request) := if x.hit.isSome then x.pos+1 else max x.start.toNat x.t.width
theorem Request.first (x : Request) :
    (x.pos=x.t.width ∨ x.start.toNat≤x.pos ∧ x.pos<x.t.width ∧ x.hit.isSome) ∧
    (∀ j, x.start.toNat≤j → j<x.pos → x.t.item j=none) := by
  have size : x.t.cells.size=x.t.width := Array.size_map ..
  have h := IndexedBuffer.findOccupied_spec x.t.cells x.start.toNat x.t.width
  change (x.pos=x.t.width ∨ x.start.toNat≤x.pos ∧ x.pos<min x.t.width x.t.cells.size ∧
    x.t.cells[x.pos]?.join.isSome) ∧ _ at h
  simp only [size,Nat.min_self,Table.at,Option.isSome_map'] at h
  refine ⟨h.1,fun j lo hi => ?_⟩
  have le : x.pos≤x.t.width := by rcases h.1 with e|p <;> omega
  have hole := h.2 j lo (Nat.lt_min.mpr ⟨hi, Nat.lt_of_lt_of_le hi le⟩)
  simpa using hole
theorem Request.miss (x : Request) (e : x.pos=x.t.width) : x.hit=none := by
  simp [hit,Table.item,e,Table.width]
theorem Request.fit (x : Request) : x.stop < UInt64.size := by
  have s : x.start.toNat < UInt64.size := UInt64.toNat_lt_size x.start
  have w : x.t.width < UInt64.size := x.t.fits
  rcases x.first.1 with end_ | ⟨lo,hi,hit⟩
  · simp only [stop,x.miss end_];change max x.start.toNat x.t.width < UInt64.size;omega
  · simp only [stop,hit,↓reduceIte];omega
def Request.frame (x : Request) (at_ : UInt64) (b : Option Pair) : Slots :=
  #[some (.reference x.t.owner),some (.word at_),b.map (fun v => .reference v.key),
    b.map (fun v => .reference v.value)]
def spec (x : Request) : Call :=
  ⟨x.frame x.start none,x.mem,x.policy,0,x.hit.isSome,x.frame x.stop.toUInt64 x.hit,x.mem⟩
end Vive.Core.Reference.Library.MapScan
