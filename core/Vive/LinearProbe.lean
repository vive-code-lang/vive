import Std

/-! A linear-probing deletion leaves a vacant slot. The table may move a
    resident into that slot precisely when its lookup visits the vacancy
    before reaching its current position. -/
namespace Vive.LinearProbe

/-- Number of forward steps from home to pos, wrapping at capacity. -/
def distance (capacity home pos : Nat) : Nat :=
  if home ≤ pos then pos - home else capacity - home + pos

private theorem distance_lt (start : home < cap) (finish : pos < cap) :
    distance cap home pos < cap := by
  unfold distance
  split <;> omega

/-- In one traversal of the table there is one step count for each slot. -/
private theorem lands_iff (start : home < cap) (finish : pos < cap) (within : step < cap) :
    (home + step) % cap = pos ↔ step = distance cap home pos := by
  by_cases nowrap : home + step < cap
  · rw [Nat.mod_eq_of_lt nowrap]
    unfold distance
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt nowrap), Nat.mod_eq_of_lt (by omega)]
    unfold distance
    split <;> omega

/-- The two word operations used by hm_close compute forward distance for any
    power-of-two table, including when the word subtraction itself underflows. -/
theorem masked_distance (bits : Nat) (fits : bits ≤ 64) (home pos mask : UInt64)
    (mask_eq : mask.toNat = 2 ^ bits - 1) (start : home.toNat < 2 ^ bits)
    (finish : pos.toNat < 2 ^ bits) :
    ((pos - home) &&& mask).toNat = distance (2 ^ bits) home.toNat pos.toNat := by
  have divides := Nat.pow_dvd_pow 2 fits
  have size : 2 ^ bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) fits
  rw [UInt64.toNat_and, mask_eq, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_sub,
      Nat.mod_mod_of_dvd _ divides]
  unfold distance
  split
  · rename_i ordered
    have value : 2 ^ 64 - home.toNat + pos.toNat = 2 ^ 64 + (pos.toNat - home.toNat) := by omega
    rw [value, Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
  · rename_i wrapped
    have rest := Nat.dvd_sub divides (Nat.dvd_refl (2 ^ bits))
    have value : 2 ^ 64 - home.toNat + pos.toNat =
        (2 ^ 64 - 2 ^ bits) + (2 ^ bits - home.toNat + pos.toNat) := by omega
    rw [value, Nat.add_mod, Nat.mod_eq_zero_of_dvd rest, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]

/-- Moving a resident back into the hole is legal exactly when its original
    probe reaches the hole in fewer steps than it takes to reach the resident. -/
theorem backshift_iff (bits : Nat) (fits : bits ≤ 64) (home hole resident mask : UInt64)
    (mask_eq : mask.toNat = 2 ^ bits - 1) (start : home.toNat < 2 ^ bits)
    (vacancy : hole.toNat < 2 ^ bits) (live : resident.toNat < 2 ^ bits) :
    (((hole - home) &&& mask).toNat < ((resident - home) &&& mask).toNat) ↔
    ∃ step < distance (2 ^ bits) home.toNat resident.toNat,
      (home.toNat + step) % (2 ^ bits) = hole.toNat := by
  rw [masked_distance bits fits home hole mask mask_eq start vacancy,
      masked_distance bits fits home resident mask mask_eq start live]
  constructor
  · intro earlier
    exact ⟨_, earlier, (lands_iff start vacancy (distance_lt start vacancy)).2 rfl⟩
  · rintro ⟨step, earlier, lands⟩
    rwa [(lands_iff start vacancy (Nat.lt_trans earlier (distance_lt start live))).1 lands] at earlier

end Vive.LinearProbe
