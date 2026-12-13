-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Suffix
import Vive.BitCount.Low

/-! The cache represents the unvisited bits of the last loaded group. -/
namespace Vive.Core.Reference.Library.MapScan
def Request.group (x : Request) := (x.start.toNat+63)/64*64
def Request.unvisited (x : Request) := x.t.entries.mapIdx fun i b => if i<x.start.toNat then none else b
def Request.bits (x : Request) (g : Nat) :=
  if g=0 then 0 else IndexedBuffer.occupiedMask x.unvisited (g-64)
def Request.groups (x : Request) (g : Nat) :=
  if x.hit.isSome then (x.pos+64-g)/64 else 0
theorem Request.bit (x : Request) (h : i<64) :
    (x.bits g).toBitVec.getLsbD i = true ↔
    g≠0 ∧ x.start.toNat≤g-64+i ∧ (x.t.item (g-64+i)).isSome := by
  unfold bits
  by_cases z : g=0
  · simp [z]
  · rw [if_neg z,IndexedBuffer.occupiedMask_bit _ _ ⟨i,h⟩]
    simp only [unvisited,Array.getElem?_mapIdx,Table.item]
    by_cases before : g-64+i<x.start.toNat
    · cases x.t.entries[g-64+i]? <;> simp [before,Nat.not_le_of_lt before]
    · cases x.t.entries[g-64+i]? <;> simp [before,Nat.le_of_not_gt before,z]

private theorem eq_bits {a b : UInt64}
    (eq : ∀ i<64, a.toBitVec.getLsbD i = true ↔ b.toBitVec.getLsbD i = true) : a=b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq (fun i h => Bool.eq_iff_iff.mpr (eq i h)))
theorem Request.fill (x : Request) (h : x.start.toNat≤g) :
    IndexedBuffer.occupiedMask x.t.cells g = x.bits (g+64) := by
  apply eq_bits
  intro i lt
  rw [bit x lt,IndexedBuffer.occupiedMask_bit _ _ ⟨i,lt⟩,Table.at,Option.isSome_map']
  simp [show x.start.toNat≤g+i by omega]
theorem Request.found (x : Request) (h : x.hit.isSome) : x.start.toNat≤x.pos ∧ x.pos<x.t.width := by
  rcases x.first.1 with e | ⟨lo,hi,_⟩
  · rw [x.miss e] at h; contradiction
  · exact ⟨lo,hi⟩
theorem Request.early (x : Request) (lim : i<64) (before : g-64+i<x.pos) :
    (x.bits g).toBitVec.getLsbD i = false := by
  apply Bool.eq_false_iff.mpr
  intro set
  obtain ⟨_,lo,used⟩ := (x.bit lim).mp set
  rw [x.first.2 _ lo before] at used
  contradiction
theorem Request.blank (x : Request) (aligned : g%64=0) (before : g≤x.pos) : x.bits g=0 := by
  by_cases zero : g=0
  · simp [bits,zero]
  apply eq_bits
  intro i h
  rw [x.early h (by omega)]
  simp
structure Window (x : Request) (g : Nat) : Prop where
  live : x.hit.isSome
  multiple : g%64=0
  inside : x.pos<g
  near : g≤x.pos+64
def Request.lane (x : Request) (g : Nat) := x.pos-(g-64)
theorem Request.next_start (x : Request) (live : x.hit.isSome) : x.advance.start.toNat=x.pos+1 := by
  change x.stop.toUInt64.toNat=_
  rw [UInt64.toNat_ofNat_of_lt' x.fit]; simp [stop,live]
namespace Window
variable {x : Request} {g : Nat}
theorem base (h : Window x g) : 64≤g := by obtain ⟨_,_,_,_⟩ := h; omega
theorem address (h : Window x g) : g-64+x.lane g=x.pos := by
  have := h.near; unfold Request.lane; omega
theorem small (h : Window x g) : x.lane g<64 := by
  have := h.base; have := h.inside;unfold Request.lane;omega
theorem target (h : Window x g) : x.advance.group=g := by
  unfold Request.group; rw [x.next_start h.live];obtain ⟨_,_,_,_⟩:=h;omega
theorem used (h : Window x g) : (x.bits g).toBitVec.getLsbD (x.lane g)=true := by
  rw [x.bit h.small,h.address]
  exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h.base),(x.found h.live).1,h.live⟩
theorem low (h : Window x g) (i) (lt : i<x.lane g) : (x.bits g).toBitVec.getLsbD i=false :=
  x.early (Nat.lt_trans lt h.small) (by have := h.address;omega)
theorem count (h : Window x g) : Vive.BitEnd.low.count (x.bits g) = (x.lane g).toUInt64 := by
  rw [←UInt64.toNat_inj,Vive.BitEnd.low_count_eq _ _ h.small h.used h.low,
    UInt64.toNat_ofNat_of_lt' (show x.lane g<2^64 by have := h.small;omega)]
theorem nonzero (h : Window x g) : x.bits g≠0 := by
  have u:=h.used; intro zero; simp [zero] at u
theorem clear (h : Window x g) : x.bits g &&& (x.bits g-1) = x.advance.bits g := by
  apply eq_bits
  intro i lt
  have earlier : (∃ j<i,(x.bits g).toBitVec.getLsbD j=true) ↔ x.lane g<i := by
    constructor
    · rintro ⟨j,lo,bit⟩
      by_cases ok : x.lane g<i
      · exact ok
      rw [h.low j (by omega)] at bit; contradiction
    · exact fun lo => ⟨_,lo,h.used⟩
  rw [Vive.BitEnd.clear_lowest_bit _ _ lt,earlier,x.bit lt,x.advance.bit lt,x.next_start h.live]
  have pos:=h.address
  have lo:=(x.found h.live).1
  constructor
  · rintro ⟨⟨nz,_,live⟩,gt⟩
    exact ⟨nz,by omega,live⟩
  · rintro ⟨nz,gt,live⟩
    exact ⟨⟨nz,by omega,live⟩,by omega⟩
end Window
end Vive.Core.Reference.Library.MapScan
