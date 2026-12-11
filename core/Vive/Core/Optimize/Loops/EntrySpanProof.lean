-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Arithmetic behind the preflights for fields and rows. -/
namespace Vive.Core.Loops.EntrySpan

/-- A word-sized remaining capacity is meaningful only after the source has
    established operand order. The subtraction may overwrite the old length's
    frame home. Its SSA definition still names the original length. -/
theorem exact_subtraction {length start count : UInt64} (ordered : start ≤ length)
    (fits : count ≤ length-start) : start.toNat + count.toNat ≤ length.toNat := by
  have h := UInt64.le_iff_toNat_le.mp fits
  rw [UInt64.toNat_sub_of_le length start ordered] at h
  have := UInt64.le_iff_toNat_le.mp ordered
  omega

/-- A fitting field at an exact displacement witnesses the preceding bytes. -/
theorem prefix_of_field {base offset extent : UInt64} {width bytes : Nat}
    (fits : base.toNat + offset.toNat < 2^64)
    (access : (base + offset).toNat + width ≤ extent.toNat)
    (covered : bytes ≤ offset.toNat + width) :
    base.toNat + bytes ≤ extent.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt fits] at access
  omega

/-- Exact row strides may differ. Their greatest common divisor bounds the
    distance between any two distinct starts, even if an input aliases another. -/
theorem stride_separation {a b s t : UInt64} {bytes : Nat}
    (left : a.toNat * s.toNat < 2^64) (right : b.toNat * t.toNat < 2^64)
    (width : bytes ≤ Nat.gcd s.toNat t.toNat) :
    let x := (a * s).toNat
    let y := (b * t).toNat
    x = y ∨ x + bytes ≤ y ∨ y + bytes ≤ x := by
  dsimp only
  rw [UInt64.toNat_mul,UInt64.toNat_mul,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right]
  let g := Nat.gcd s.toNat t.toNat
  have multiples {n step : Nat} (h : g ∣ step) : g ∣ n * step := Nat.dvd_mul_left_of_dvd h n
  obtain ⟨i,hi⟩ := multiples (n := a.toNat) (Nat.gcd_dvd_left s.toNat t.toNat)
  obtain ⟨j,hj⟩ := multiples (n := b.toNat) (Nat.gcd_dvd_right s.toNat t.toNat)
  rw [hi,hj]
  have apart {u v : Nat} (h : u < v) : g*u + bytes ≤ g*v := by
    exact Nat.le_trans (Nat.add_le_add_left width _) (by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left g (Nat.succ_le_of_lt h))
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact .inr (.inl (apart h))
  · exact .inl (by rw [h])
  · exact .inr (.inr (apart h))

theorem field_in_window {first count stride phase width extent lap : Nat}
    (preflight : first + count*stride ≤ extent) (member : lap < count)
    (field : phase + width ≤ stride) :
    first + lap*stride + phase + width ≤ extent := by
  have bound := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt member)
  rw [Nat.succ_mul] at bound
  omega

theorem word_field_in_window {first count stride phase extent lap : UInt64} {width : Nat}
    (preflight : first.toNat + count.toNat*stride.toNat ≤ extent.toNat)
    (member : lap.toNat < count.toNat) (field : phase.toNat + width ≤ stride.toNat) :
    (first + lap*stride + phase).toNat + width ≤ extent.toNat := by
  have fit := field_in_window preflight member field
  have lim := extent.toNat_lt
  have product : lap.toNat*stride.toNat < 2^64 := by omega
  have base : first.toNat + lap.toNat*stride.toNat < 2^64 := by omega
  have offset : first.toNat + lap.toNat*stride.toNat + phase.toNat < 2^64 := by omega
  simpa only [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt product,
    Nat.mod_eq_of_lt base,Nat.mod_eq_of_lt offset] using fit

theorem divided_window {first room count stride extent : Nat}
    (preflight : first + room ≤ extent) (fits : count ≤ room / stride) :
    first + count*stride ≤ extent := by
  have bound := Nat.le_trans (Nat.mul_le_mul_right stride fits) (Nat.div_mul_le_self room stride)
  omega

end Vive.Core.Loops.EntrySpan
