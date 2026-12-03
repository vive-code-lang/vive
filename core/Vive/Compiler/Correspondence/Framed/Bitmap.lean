-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Membership

namespace Vive.Compiler.Correspondence.Framed

/-- Unsigned subtraction when a cluster of word literals begins above
    zero. Values below the base wrap in the same 64-bit domain. -/
def displacement (base x : Nat) := (x + 2^64 - base) % 2^64

private theorem displacement_eq (x k base : Nat) (bx : x < 2^64) (bk : k < 2^64) (lo : base ≤ k) :
    displacement base x = k - base ↔ x = k := by
  unfold displacement
  omega

def bitmap (keys : List Nat) (base : Nat) := mask 0 (keys.map (· - base))

/-- An unsigned distance check followed by a shift into this bitmap
    accepts exactly one of the written keys. The base may be close to
    the largest word. -/
theorem bitmap_iff (keys : List Nat) (base x : Nat) (bx : x < 2^64)
    (bounds : ∀ k ∈ keys, base ≤ k ∧ k < base + 64 ∧ k < 2^64) :
    displacement base x < 64 ∧ (bitmap keys base).testBit (displacement base x % 64) = true ↔ x ∈ keys := by
  have key : displacement base x ∈ keys.map (· - base) ↔ x ∈ keys := by
    constructor
    · intro h
      obtain ⟨k, hk, eq⟩ := List.mem_map.mp h
      obtain ⟨lo, _, bk⟩ := bounds k hk
      rwa [(displacement_eq x k base bx bk lo).mp eq.symm]
    · intro h
      obtain ⟨lo, _, _⟩ := bounds x h
      exact List.mem_map.mpr ⟨x, h, ((displacement_eq x x base bx bx lo).mpr rfl).symm⟩
  have test (ok : displacement base x < 64) :
      (bitmap keys base).testBit (displacement base x % 64) = true ↔ x ∈ keys := by
    have div : displacement base x / 64 = 0 := by omega
    simpa [div, bitmap] using (mask_iff (displacement base x) (keys.map (· - base))).trans key
  constructor
  · intro ⟨ok, bit⟩
    exact (test ok).mp bit
  · intro hx
    obtain ⟨lo, hi, _⟩ := bounds x hx
    have ok : displacement base x < 64 := by
      rw [(displacement_eq x x base bx bx lo).mpr rfl]
      omega
    exact ⟨ok, (test ok).mpr hx⟩

def bitmapBase? (keys : List Nat) (arms : Nat) : Option Nat :=
  let base := if keys.all (· < 64) then 0 else keys.min?.getD 0
  if arms > (if base == 0 then 4 else 5) ∧
      ∀ k ∈ keys, base ≤ k ∧ k < base + 64 ∧ k < 2^64 then some base
  else none

theorem selected_bitmap_iff (chosen : bitmapBase? keys arms = some base) (bx : x < 2^64) :
    displacement base x < 64 ∧ (bitmap keys base).testBit (displacement base x % 64) = true ↔ x ∈ keys := by
  apply bitmap_iff keys base x bx
  unfold bitmapBase? at chosen
  dsimp only at chosen
  generalize (if keys.all (· < 64) then 0 else keys.min?.getD 0) = b at chosen
  generalize (if b == 0 then 4 else 5) = threshold at chosen
  split at chosen
  · rename_i ok
    cases chosen
    exact ok.2
  · contradiction

end Vive.Compiler.Correspondence.Framed
