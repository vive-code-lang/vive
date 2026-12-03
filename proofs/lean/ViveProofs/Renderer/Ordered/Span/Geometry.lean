-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Span.Address

/-! Recover the endpoint inequalities from the unsigned comparisons
    and divisions. Both the first byte window and the final window
    fit within the original extent. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.C.Scalar.Ordered.Span
variable {a : Arguments} {first : UInt64}

theorem window (a : Arguments) (k : UInt64) : a.missing k = false ↔ k.toNat+a.width.toNat ≤ a.extent.toNat := by
  by_cases small : k ≤ a.extent
  · have := UInt64.le_iff_toNat_le.mp small
    simp [Arguments.missing,UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ small]
    omega
  · rw [UInt64.le_iff_toNat_le] at small
    simp [Arguments.missing,UInt64.lt_iff_toNat_lt,show a.extent.toNat < k.toNat by omega]
    omega

def room (a : Arguments) (first : UInt64) :=
  if a.down then first.toNat else a.extent.toNat-first.toNat-a.width.toNat

theorem room_exact (h : first.toNat+a.width.toNat ≤ a.extent.toNat) : (a.room first).toNat = room a first := by
  have pos := UInt64.toNat_sub_of_le a.extent first (UInt64.le_iff_toNat_le.mpr (by omega))
  have fits := UInt64.toNat_sub_of_le (a.extent-first) a.width (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold Arguments.room room
  split <;> simp [pos,fits]

def distance (a : Arguments) := (a.count.toNat-1)*a.step.toNat

def bound (a : Arguments) (first : UInt64) := first.toNat+a.width.toNat ≤ a.extent.toNat ∧ distance a ≤ room a first

theorem admitted (nz : a.count.toNat > 0) : a.within first = true ↔ bound a first := by
  have pos : (1:UInt64) ≤ a.count := UInt64.le_iff_toNat_le.mpr nz
  have count : (a.count-1).toNat = a.count.toNat-1 := UInt64.toNat_sub_of_le _ _ pos
  unfold Arguments.within Arguments.enough
  rw [Bool.and_eq_true,Bool.not_eq_true',window,Runtime.unscaled,count]
  by_cases ok : first.toNat+a.width.toNat ≤ a.extent.toNat
  · rw [room_exact ok]; rfl
  · simp [bound,ok]

end ViveProofs.Renderer.Ordered.Span
