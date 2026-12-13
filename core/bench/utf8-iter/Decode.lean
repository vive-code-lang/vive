namespace Vive.Std.Utf8Chars

private def payload (x : BitVec 64) := x &&& 63
private def forward (acc x : BitVec 64) := (acc <<< 6) ||| payload x

/-- If a mask retains the last six bits, we can apply it to the prefix
    before appending the continuation byte. -/
private theorem mask_forward (a b m : BitVec 64) (hm : 63#64 &&& m = 63#64) :
    forward a b &&& m = forward (a &&& (m >>> 6)) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have keeps := congrArg (fun x : BitVec 64 => x[i]) hm
  simp only [BitVec.getElem_and] at keeps
  by_cases h : i < 6
  · simp [forward, payload, hi, h, Bool.and_assoc, keeps]
  · simp [forward, payload, hi, h, Bool.and_or_distrib_right, Bool.and_assoc, keeps,
      show 6 + (i - 6) = i by omega]

/-- A two-byte lead has bit 5 clear. The reverse decoder can use the
    continuation mask until it knows the width. -/
theorem two_orders (a b : BitVec 64) (lo : 192 ≤ a.toNat) (hi : a.toNat < 224) :
    forward (a &&& 31) b = (payload b ||| (payload a <<< 6)) := by
  have lead : a &&& 31 = payload a := by
    apply BitVec.eq_of_toNat_eq
    simp only [payload, BitVec.toNat_and]
    change a.toNat &&& (2^5 - 1) = a.toNat &&& (2^6 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [forward, lead, BitVec.or_comm]

theorem three_orders (a b c : BitVec 64) :
    forward (forward (a &&& 31) b &&& 1023) c =
    (payload c ||| (payload b <<< 6) ||| ((a &&& 15) <<< 12)) := by
  rw [mask_forward _ b 1023 (by decide), BitVec.and_assoc]
  change forward (forward (a &&& 15) b) c = _
  simp [forward, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
    BitVec.or_assoc, BitVec.or_comm]

theorem four_orders (a b c d : BitVec 64) :
    forward (forward (forward (a &&& 31) b &&& 1023) c &&& 32767) d =
    (payload d ||| (payload c <<< 6) ||| (payload b <<< 12) ||| ((a &&& 7) <<< 18)) := by
  rw [mask_forward _ c 32767 (by decide), BitVec.and_assoc]
  change forward (forward (forward (a &&& 31) b &&& 511) c) d = _
  rw [mask_forward _ b 511 (by decide), BitVec.and_assoc]
  change forward (forward (forward (a &&& 7) b) c) d = _
  simp [forward, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
    BitVec.or_assoc, BitVec.or_comm]

#print axioms two_orders
#print axioms three_orders
#print axioms four_orders
end Vive.Std.Utf8Chars
