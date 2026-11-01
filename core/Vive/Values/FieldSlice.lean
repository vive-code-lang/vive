import Vive.Values.CopyBytes.Fields

/-! Packed fields are storage representations of one machine word. -/
namespace Vive.Values.FieldSlice

/-- A physical octet sequence, least significant octet first. -/
def packLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * packLE bs

theorem pack_lt (bs : List UInt8) : packLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have octet : b.toNat < 256 := b.toNat_lt_size
    simp only [packLE, List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ bs.length) 256]
    omega

theorem pack_append (left right : List UInt8) :
    packLE (left ++ right) = packLE left + 256 ^ left.length * packLE right := by
  induction left with
  | nil => simp [packLE]
  | cons b bs ih =>
    simp only [List.cons_append, packLE, List.length_cons, Nat.pow_succ, ih, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ bs.length) 256, Nat.mul_assoc, Nat.add_assoc]

private theorem split (xs : List UInt8) (h : k ≤ xs.length) :
    packLE xs = packLE (xs.take k) + 256^k * packLE (xs.drop k) := by
  have e := pack_append (xs.take k) (xs.drop k)
  simpa [List.length_take_of_le h] using e

private theorem take_lt (xs : List UInt8) (h : k ≤ xs.length) :
    packLE (xs.take k) < 256^k := by
  simpa [List.length_take_of_le h] using pack_lt (xs.take k)

theorem pack_drop (xs : List UInt8) (h : k ≤ xs.length) :
    packLE xs / 256^k = packLE (xs.drop k) := by
  rw [split xs h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (take_lt xs h), Nat.zero_add]

theorem pack_take (xs : List UInt8) (h : k ≤ xs.length) :
    packLE xs % 256^k = packLE (xs.take k) := by
  rw [split xs h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (take_lt xs h)]

private theorem pow_bytes (n : Nat) : 2^(8*n) = 256^n := by
  rw [Nat.pow_mul]

/-- A byte-aligned, nonempty field of any one- through eight-byte representation.
    These are the actual Values word operations, including their masked shift. -/
theorem slice_word (xs : List UInt8) (j n : Nat) (fits : xs.length ≤ 8)
    (positive : 0 < n) (inside : j+n ≤ xs.length) :
    ((.band : Bin).eval ((.shr : Bin).eval (packLE xs).toUInt64 (8*j).toUInt64)
      (256^n-1).toUInt64).toNat = packLE ((xs.drop j).take n) := by
  have cap : 256^8 = 2^64 := by decide
  have word : packLE xs < 2^64 := by
    rw [← cap]
    exact Nat.lt_of_lt_of_le (pack_lt xs) (Nat.pow_le_pow_right (by decide) fits)
  have maskBound : 256^n ≤ 2^64 := by
    rw [← cap]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have maskWord : 256^n-1 < 2^64 := by omega
  have shiftSmall : 8*j < 64 := by omega
  have shiftWord : 8*j < 2^64 := by omega
  have toNat {v : Nat} (h : v < 2^64) : v.toUInt64.toNat = v := by
    exact UInt64.toNat_ofNat_of_lt' h
  simp only [IR.Bin.eval, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_mod,
    toNat word, toNat shiftWord, toNat maskWord]
  change (packLE xs >>> ((8*j % 64) % 64)) &&& (256^n-1) = _
  rw [Nat.mod_eq_of_lt shiftSmall, Nat.mod_eq_of_lt shiftSmall, Nat.shiftRight_eq_div_pow,
      pow_bytes, ← pow_bytes n, Nat.and_two_pow_sub_one_eq_mod, pow_bytes,
      pack_drop xs (by omega), pack_take (xs.drop j) (by simp only [List.length_drop]; omega)]

/-- Offset `p` counts bytes from the start of the physical big-endian field.
    A window of width `n` begins at significance `length - (p+n)`. -/
theorem slice_word_be (xs : List UInt8) (p n : Nat) (fits : xs.length ≤ 8)
    (positive : 0 < n) (inside : p+n ≤ xs.length) :
    ((.band : Bin).eval
      ((.shr : Bin).eval (packLE xs.reverse).toUInt64 (8*(xs.length-(p+n))).toUInt64)
      (256^n-1).toUInt64).toNat = packLE ((xs.drop p).take n).reverse := by
  let j := xs.length-(p+n)
  have back : xs.length-j = p+n := by dsimp [j]; omega
  have e := slice_word xs.reverse j n (by simpa using fits) positive
    (by simp only [List.length_reverse]; dsimp [j]; omega)
  rw [List.drop_reverse, back, List.take_reverse, List.length_take_of_le inside,
    show p+n-n = p by omega, List.drop_take, show p+n-p = n by omega] at e
  exact e

private theorem eq_of_octets {n x y : Nat} (hx : x < 256^n) (hy : y < 256^n)
    (lanes : ∀ k < n, x / 256^k % 256 = y / 256^k % 256) : x = y := by
  induction n generalizing x y with
  | zero => simp only [Nat.pow_zero] at hx hy; omega
  | succ n ih =>
    have upper (v : Nat) (h : v < 256^(n+1)) : v/256 < 256^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [Nat.pow_succ] using h
    have high := ih (upper x hx) (upper y hy) (by
      intro k hk
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ'] using lanes (k+1) (by omega))
    have low := lanes 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at low
    have ax := Nat.mod_add_div x 256
    have ay := Nat.mod_add_div y 256
    omega

private theorem pack_octet (xs : List UInt8) (hk : k < xs.length) :
    packLE xs / 256^k % 256 = xs[k].toNat := by
  rw [pack_drop xs (Nat.le_of_lt hk), List.drop_eq_getElem_cons hk, packLE,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (UInt8.toNat_lt_size _)]

open Reference

/-- Read the reference region in increasing order of significance. -/
def regionOctets (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout) : List UInt8 :=
  List.ofFn fun k : Fin l.bytes =>
    m.regions[v.region]![v.start+i+(if l.bigEndian then l.bytes-1-k.val else k.val)]!

theorem pack_wordAt (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout) :
    packLE (regionOctets v m i l) = (v.wordAt m i l).toNat := by
  have len : (regionOctets v m i l).length = l.bytes := by simp [regionOctets]
  apply eq_of_octets (n := l.bytes)
  · simpa [len] using pack_lt (regionOctets v m i l)
  · have max : l.maxValue.toNat+1 = 256^l.bytes := by cases l <;> decide
    have fit := UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits v m i l)
    omega
  · intro k hk
    rw [pack_octet _ (by omega)]
    let lane := if l.bigEndian then l.bytes-1-k else k
    have laneIn : lane < l.bytes := by dsimp [lane]; split <;> omega
    have shift : l.shiftAt lane = 8*k := by
      simp only [ByteLayout.shiftAt, lane]
      cases e : l.bigEndian <;> simp [e] <;> omega
    have width : l.bytes ≤ 8 := by cases l <;> decide
    have small : 8*k < 64 := by omega
    have shiftNat : (8*k).toUInt64.toNat = 8*k :=
      UInt64.toNat_ofNat_of_lt' (by change 8*k < 2^64; omega)
    have eqn := congrArg UInt8.toNat (CopyBytes.lane_roundtrip v m i lane l laneIn)
    rw [shift, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, shiftNat,
        Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow, pow_bytes] at eqn
    simpa only [regionOctets, List.getElem_ofFn, lane] using eqn.symm

/-- Apply the actual word operations directly to a word loaded by the
    reference machine. The output is exactly this window of region bytes. -/
theorem slice_wordAt (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout)
    (j n : Nat) (positive : 0 < n) (inside : j+n ≤ l.bytes) :
    ((.band : Bin).eval ((.shr : Bin).eval (v.wordAt m i l) (8*j).toUInt64)
      (256^n-1).toUInt64).toNat = packLE (((regionOctets v m i l).drop j).take n) := by
  have len : (regionOctets v m i l).length = l.bytes := by simp [regionOctets]
  have width : l.bytes ≤ 8 := by cases l <;> decide
  have e := slice_word (regionOctets v m i l) j n (by omega) positive (by omega)
  have roundtrip (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat
  rwa [pack_wordAt, roundtrip] at e

/-- Exact checked field load, including the original slots and memory on short input. -/
theorem load_region (get : readByteView slots src = .ok v) (atWord : readArg slots idx = .ok off) :
    runOp policy slots m (.byteLoad dst src idx l) =
      if off.toNat+l.bytes ≤ v.length then
        .ok ⟨true, slots.set! dst (some (.word (packLE (regionOctets v m off.toNat l)).toUInt64)), m⟩
      else .ok ⟨false, slots, m⟩ := by
  have roundtrip (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat
  rw [pack_wordAt, roundtrip]
  by_cases inside : off.toNat+l.bytes ≤ v.length <;>
    simp [runOp, get, atWord, inside, bind, Except.bind, pure, Except.pure]
  all_goals omega

/-- Refusing an out-of-range or oversized store does not change the region. -/
theorem store_refusal (get : readByteView slots dst = .ok v) (atWord : readArg slots idx = .ok off)
    (source : readArg slots arg = .ok w)
    (refused : v.length < off.toNat+l.bytes ∨ l.maxValue < w) :
    runOp policy slots m (.byteStore dst idx arg l) = .ok ⟨false, slots, m⟩ := by
  rcases refused with short | oversized <;>
    simp [runOp, get, atWord, source, *, bind, Except.bind, pure, Except.pure]

end Vive.Values.FieldSlice
