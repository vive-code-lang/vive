-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Demand.Selection
import ViveProofs.Renderer.ByteAccess.Effects

/-! A narrowed load retains exactly its selected significance lanes.
    Applying the demanded mask recovers the reference observation. -/
namespace ViveProofs.Renderer.ByteAccess.Demand
open Vive.Core

open Reference
open BitDemand (Footprint)

private def lane (l : ByteLayout) (k : Nat) := if l.bigEndian then l.bytes-1-k else k

private theorem in_lane (l : ByteLayout) (hi : k < l.bytes) : lane l k < l.bytes := by
  unfold lane
  split <;> omega

private theorem shift (l : ByteLayout) (hi : k < l.bytes) : l.shiftAt (lane l k) = 8*k := by
  simp only [ByteLayout.shiftAt,lane]
  split <;> omega

theorem value_lane (v : ByteView) (m : Memory) (at_ : Nat) (l : ByteLayout) (inside : k < l.bytes) :
    octet (v.wordAt m at_ l) k = ByteIO.fetch v m at_ (lane l k) := by
  rw [octet,←shift l inside]
  exact CopyBytes.lane_roundtrip v m at_ _ l (in_lane l inside)

theorem value_past (v : ByteView) (m : Memory) (at_ : Nat) (l : ByteLayout) (hi : k < 8) (out : l.bytes ≤ k) :
    octet (v.wordAt m at_ l) k = 0 := by
  apply high _ hi
  have max : l.maxValue.toNat+1 = 256^l.bytes := by cases l <;> decide
  have bound := UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits v m at_ l)
  have power := Nat.pow_le_pow_right (n := 256) (by decide) out
  omega

private theorem Window.displacement (selected : Window l mask f low) (inside : i < f.layout.bytes) :
    f.offset + lane f.layout i = lane l (low+i) := by
  have size := selected.range
  rw [selected.address,lane,lane]
  rcases selected.endian with one | same
  · rw [one] at inside size ⊢
    change i < 1 at inside
    change low+1 ≤ l.bytes at size
    simp only [show ByteLayout.u8.bytes=1 from rfl,show ByteLayout.u8.bigEndian=false from rfl,Bool.false_eq_true,ite_false]
    split <;> omega
  · rw [same]
    split <;> omega

/-- Bytes within the selected span retain their original significance.
    The rest of the output word is zero. -/
theorem Window.octet (h : Window l mask f low) (v : ByteView) (m : Memory) (at_ : Nat) (hi : i < 8) :
    Demand.octet (payload v m at_ f) i =
      if low ≤ i ∧ i < low+f.layout.bytes then Demand.octet (v.wordAt m at_ l) i else 0 := by
  have room := h.range
  rw [payload,h.shift,Demand.shifted _ h.width hi]
  by_cases before : i < low
  · rw [if_pos before,if_neg (by omega)]
  rw [if_neg before]
  by_cases take : i < low + f.layout.bytes
  · have sub : i-low < f.layout.bytes := by omega
    rw [if_pos (by omega),value_lane _ _ _ _ sub,value_lane _ _ _ _ (by omega)]
    have pos := h.displacement sub
    rw [show low+(i-low) = i by omega] at pos
    simp [ByteIO.fetch,Nat.add_assoc,pos]
  · rw [if_neg (by omega)]
    exact value_past _ _ _ _ (by omega) (by omega)

theorem Window.equal (h : Window l mask f low) (v : ByteView) (m : Memory) (at_ : Nat) :
    payload v m at_ f &&& mask = v.wordAt m at_ l &&& mask := by
  apply eq_of_octets
  intro i hi
  rw [octet_and,octet_and,h.octet _ _ _ hi]
  by_cases inside : i < l.bytes
  · by_cases observe : Demand.octet mask i = 0
    · simp [observe]
    · rw [if_pos (h.covers inside observe)]
  · simp [value_past v m at_ l hi (Nat.le_of_not_gt inside)]

theorem window_equal (picked : BitDemand.window? l mask = some f) (v : ByteView) (m : Memory) (at_ : Nat) :
    payload v m at_ f &&& mask = v.wordAt m at_ l &&& mask := by
  obtain ⟨_,_,selected⟩ := selected picked
  exact selected.equal v m at_

end ViveProofs.Renderer.ByteAccess.Demand
