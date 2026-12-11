-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout.Bounds
import Vive.Core.Optimize.BitDemand.Masks
import ViveProofs.Renderer.ByteAccess.Demand.Octets

/-! Every narrower read selected by the producer covers all
    nonzero significance lanes of its demanded mask. -/
namespace ViveProofs.Renderer.ByteAccess.Demand
open Vive.Core

open BitDemand (Footprint)

private theorem bounds (got : BitDemand.byteSpan?.go mask n lo hi = some (first,stop))
    (occupied : i < n ∨ lo ≤ i ∧ i < hi) (hit : octet mask i ≠ 0) : first ≤ i ∧ i < stop := by
  induction n generalizing lo hi with
  | zero =>
    simp only [BitDemand.byteSpan?.go] at got
    split at got
    · cases Option.some.inj got
      omega
    · contradiction
  | succ n ih =>
    rw [BitDemand.byteSpan?.go] at got
    split at got
    · rename_i empty
      have different : i ≠ n := fun eq => hit (by subst i; exact beq_iff_eq.mp empty)
      exact ih got (by omega)
    · exact ih got (by omega)

/-- The physical window has compatible byte order, the correct
    displacement and shift, and includes every potentially observed
    bit of the logical field. Lane zero is least significant. -/
structure Window (l : ByteLayout) (mask : UInt64) (f : Footprint) (low : Nat) : Prop where
  logical : f.logical = l
  range : low + f.layout.bytes ≤ l.bytes
  endian : f.layout = .u8 ∨ f.layout.bigEndian = l.bigEndian
  shift : f.shift = 8*low
  address : f.offset = if l.bigEndian then l.bytes - low - f.layout.bytes else low
  covers : ∀ {i}, i < l.bytes → octet mask i ≠ 0 → low ≤ i ∧ i < low + f.layout.bytes

theorem full (l : ByteLayout) (mask : UInt64) : Window l mask (.full l) 0 := by
  exact ⟨rfl,by simp [Footprint.full],.inr rfl,rfl,by simp [Footprint.full],fun h _ => by simpa [Footprint.full] using h⟩

theorem Window.width (chosen : Window l mask f low) : low < 8 := by
  have := ByteLayout.width l
  have := ByteLayout.width f.layout
  have := chosen.range
  omega

theorem Window.single (chosen : Window l mask f low) (one : l = .u8) : f = .full .u8 := by
  subst l
  obtain ⟨logical,extent,_,shift,at_,_⟩ := chosen
  have positive := (ByteLayout.width f.layout).1
  change low+f.layout.bytes ≤ 1 at extent
  have small : low = 0 := by omega
  have unit : f.layout = .u8 := by
    cases e : f.layout <;> simp [e,ByteLayout.bytes] at extent ⊢ <;> omega
  cases f
  simp_all [ByteLayout.bigEndian,Footprint.full]

/-- The chosen layout contains the demanded interval. -/
theorem selected (selected : BitDemand.window? l mask = some f) :
    f.layout.bytes < l.bytes ∧ ∃ low, Window l mask f low := by
  unfold BitDemand.window? at selected
  obtain ⟨⟨first,stop⟩,span_,selected⟩ := Option.bind_eq_some.mp selected
  obtain ⟨smaller,choice,selected⟩ := Option.bind_eq_some.mp selected
  cases Option.some.inj selected
  obtain ⟨layout,member,test⟩ := List.exists_of_findSome?_eq_some choice
  split at test
  next capacity =>
    cases Option.some.inj test
    let low := min first (l.bytes-layout.bytes)
    have order : layout = .u8 ∨ layout.bigEndian = l.bigEndian := by
      cases e : l.bigEndian <;> simp [e] at member
      all_goals rcases member with rfl|rfl|rfl|rfl|rfl <;> simp [ByteLayout.bigEndian]
    have valid : low+layout.bytes ≤ l.bytes := by dsimp [low]; omega
    exact ⟨capacity.2,low,rfl,valid,order,Nat.mul_comm _ _,rfl,fun inside bit => by
      have ends := bounds span_ (.inl inside) bit
      change low ≤ _ ∧ _ < low+layout.bytes
      dsimp [low]
      omega⟩
  next => contradiction

end ViveProofs.Renderer.ByteAccess.Demand
