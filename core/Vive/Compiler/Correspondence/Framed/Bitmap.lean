-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Membership
import Vive.Surface.Frame.LiteralWindow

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

open Surface.Frame (LiteralWindow)

def accepts : LiteralWindow → Nat → Prop
  | .dense width, d => d < width
  | .sparse bits, d => d < 64 ∧ bits.testBit (d % 64) = true

private theorem full_bitmap (d n : Nat) (size : n ≤ 64) :
    d < n ↔ d < 64 ∧ (2^n-1).testBit (d % 64) = true := by
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

/-- Independently check the proposed guard against the written keys.
    The equivalence includes unsigned subtraction below the base. -/
def certifiedWindow? (keys : List Nat) (arms : Nat) (results : Option (List (List Nat)) := none) :
    Option {p : Nat × LiteralWindow //
      ∀ x, x < 2^64 → (accepts p.2 (displacement p.1 x) ↔ x ∈ keys)} := do
  let (base,win) ← Surface.Frame.literalWindow? keys.toArray arms results
  if bounds : ∀ k ∈ keys, base ≤ k ∧ k < base + 64 ∧ k < 2^64 then
    match win with
    | .dense n =>
      if h : n ≤ 64 ∧ bitmap keys base = 2^n-1 then
        return ⟨(base,.dense n),fun x bx => by
          exact (full_bitmap _ n h.1).trans (h.2 ▸ bitmap_iff keys base x bx bounds)⟩
      else none
    | .sparse bits =>
      if h : bitmap keys base = bits then
        return ⟨(base,.sparse bits),fun x bx => h ▸ bitmap_iff keys base x bx bounds⟩
      else none
  else none

end Vive.Compiler.Correspondence.Framed
