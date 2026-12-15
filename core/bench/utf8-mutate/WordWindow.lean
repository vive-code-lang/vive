import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

/-- A read of a child stays inside the logical byte extent and its initialized words. -/
theorem window_read_extent (logical initialized first size child childSize index width : Nat)
    (backing : (logical + 7) / 8 ≤ initialized)
    (parent : first + size ≤ logical) (nested : child + childSize ≤ size)
    (read : index + width ≤ childSize) :
    first + child + index + width ≤ logical ∧ logical ≤ 8 * initialized := by omega

/-- A straddling nonempty read touches a second initialized word. -/
theorem window_second_word (absolute width initialized : Nat) (fits : absolute + width ≤ 8 * initialized)
    (straddles : 8 - absolute % 8 < width) :
    absolute / 8 + 1 < initialized := by omega

private def equalLanes (word : BitVec 64) (byte : BitVec 8) : BitVec 64 :=
  let bits := word ^^^ (byte.setWidth 64 * 0x0101010101010101)
  let low := (bits &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f
  ~~~(low ||| bits ||| 0x7f7f7f7f7f7f7f7f)

private abbrev laneMask : BitVec 64 := 0x7f7f7f7f7f7f7f7f

/-- Extraction distributes over word addition when its low bits cannot carry
    into the chosen byte and the complete sum fits in the word. -/
private theorem extract_add_without_carry (x y : BitVec 64) (start : Nat)
    (fits : x.toNat + y.toNat < 2^64)
    (noCarry : ¬ 2^start ≤ x.toNat % 2^start + y.toNat % 2^start) :
    (x + y).extractLsb' start 8 = x.extractLsb' start 8 + y.extractLsb' start 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt fits, Nat.add_div (Nat.pow_pos (by decide) : 0 < 2^start),
      if_neg noCarry, Nat.add_zero, Nat.add_mod]

private theorem add_lane (bits bias : BitVec 64) (k : Fin 8) (small : bias &&& laneMask = bias) :
    ((bits &&& laneMask) + bias).extractLsb' (8*k.val) 8 =
    (bits &&& laneMask).extractLsb' (8*k.val) 8 + bias.extractLsb' (8*k.val) 8 := by
  apply extract_add_without_carry
  · have bounded (v : BitVec 64) : (v &&& laneMask).toNat ≤ laneMask.toNat := by
      rw [BitVec.toNat_and]
      exact Nat.and_le_right
    rw [← small]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (bounded bits) (bounded bias))
      (by decide : laneMask.toNat + laneMask.toNat < 2^64)
  · have bounded (v : BitVec 64) :
        (v &&& laneMask).toNat % 2^(8*k.val) ≤ laneMask.toNat % 2^(8*k.val) := by
      rw [BitVec.toNat_and, Nat.and_mod_two_pow]
      exact Nat.and_le_right
    have room : ∀ lane : Fin 8, laneMask.toNat % 2^(8*lane.val) + laneMask.toNat % 2^(8*lane.val)
        < 2^(8*lane.val) := by decide
    rw [← small]
    exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.add_le_add (bounded bits) (bounded bias)) (room k))

/-- The high bit of the one-byte computation is set precisely at zero. -/
private theorem byte_test : ∀ (x : BitVec 8),
    (~~~ (((x &&& 127) + 127) ||| x ||| 127)).extractLsb' 7 1 = 1 ↔ x = 0 := by decide

private theorem repeated_byte : ∀ (byte : BitVec 8) (k : Fin 8),
    (byte.setWidth 64 * (0x0101010101010101 : BitVec 64)).extractLsb' (8*k.val) 8 = byte := by decide

private theorem byte_mask : ∀ (k : Fin 8), laneMask.extractLsb' (8*k.val) 8 = 127 := by decide

private theorem extract_not (x : BitVec 64) (k : Fin 8) :
    (~~~x).extractLsb' (8*k.val) 8 = ~~~(x.extractLsb' (8*k.val) 8) := by
  have limit := k.isLt
  ext i hi
  simp [hi]
  omega

private theorem high_bit (x : BitVec 64) (k : Fin 8) :
    x.extractLsb' (8*k.val+7) 1 = (x.extractLsb' (8*k.val) 8).extractLsb' 7 1 := by
  ext i hi
  have iz : i = 0 := by omega
  subst i
  simp

/-- Each set bit marks an actual matching byte, even beside a zero or one
    byte. The same mask therefore locates the first and last matching lanes. -/
theorem window_equal_lane (word : BitVec 64) (wanted : BitVec 8) (k : Nat) (in_range : k < 8) :
    (equalLanes word wanted).extractLsb' (8*k+7) 1 = 1 ↔
      word.extractLsb' (8*k) 8 = wanted := by
  let lane : Fin 8 := ⟨k, in_range⟩
  let bits := word ^^^ (wanted.setWidth 64 * 0x0101010101010101)
  change ((~~~ (((bits &&& laneMask) + laneMask) ||| bits ||| laneMask)).extractLsb' (8*lane.val+7) 1 = 1) ↔ _
  rw [high_bit _ lane, extract_not, BitVec.extractLsb'_or, BitVec.extractLsb'_or,
    add_lane _ _ _ BitVec.and_self, BitVec.extractLsb'_and, byte_mask, byte_test]
  change ((word ^^^ _).extractLsb' (8*lane.val) 8 = 0) ↔ _
  rw [BitVec.extractLsb'_xor, repeated_byte wanted lane]
  exact BitVec.xor_eq_zero_iff

private abbrev ones : BitVec 64 := 0x0101010101010101

private theorem carry_through_byte (w y : BitVec 64) (i : Nat) :
    BitVec.carry (i+8) w y false =
      BitVec.carry 8 (w.extractLsb' i 8) (y.extractLsb' i 8) (BitVec.carry i w y false) := by
  suffices ∀ m ≤ 8, BitVec.carry (i+m) w y false =
      BitVec.carry m (w.extractLsb' i 8) (y.extractLsb' i 8) (BitVec.carry i w y false) from this 8 (by decide)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    rw [← Nat.add_assoc, BitVec.carry_succ, BitVec.carry_succ, ih (by omega)]
    simp [show m < 8 by omega]

private theorem addend_high : ∀ k : Fin 8, (-ones).getLsbD (8*k+7) = true := by decide
private theorem addend_byte : ∀ k : Fin 8, (-ones).extractLsb' (8*k) 8 = if k.val = 0 then 255 else 254 := by decide

private theorem not_borrowed (x : BitVec 64) (k : Nat) (hk : k < 8) :
    ((x - ones) &&& ~~~x).getLsbD (8*k+7) = false ↔ BitVec.carry (8*k+8) x (-ones) false = true := by
  have limit : 8*k+7 < 64 := by omega
  rw [show 8*k+8 = (8*k+7)+1 by omega, BitVec.carry_succ, BitVec.sub_toAdd,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_add (i_lt := limit), addend_high ⟨k,hk⟩]
  cases x.getLsbD (8*k+7) <;> cases BitVec.carry (8*k+7) x (-ones) false <;> simp [limit]

private theorem carry_nonzero_byte : ∀ (x : BitVec 8) (c : Bool),
    BitVec.carry 8 x (if c then 254 else 255) c = true ↔ x ≠ 0 := by decide

private theorem next_mark (x : BitVec 64) (k : Nat) (hk : k < 8)
    (prior : ∀ j < k, ((x - ones) &&& ~~~x).getLsbD (8*j+7) = false) :
    ((x - ones) &&& ~~~x).getLsbD (8*k+7) = false ↔ x.extractLsb' (8*k) 8 ≠ 0 := by
  rw [not_borrowed x k hk, carry_through_byte, addend_byte ⟨k,hk⟩]
  cases k with
  | zero =>
    simp only [Nat.mul_zero, BitVec.carry_zero]
    exact carry_nonzero_byte _ false
  | succ k =>
    have hc := (not_borrowed x k (by omega)).mp (prior k (by omega))
    rw [show 8*(k+1) = 8*k+8 by omega, hc]
    exact carry_nonzero_byte _ true

/-- Checking only presence lets the block scan subtract across byte
    boundaries. A spurious mark always has a genuine one below it. -/
theorem window_group_empty (word : BitVec 64) (byte : BitVec 8) :
    let diff := word ^^^ (byte.setWidth 64 * ones)
    (∀ k < 8, ((diff - ones) &&& ~~~diff).getLsbD (8*k+7) = false) ↔
      ∀ k < 8, word.extractLsb' (8*k) 8 ≠ byte := by
  intro diff
  have eqByte (k : Nat) (hk : k < 8) : diff.extractLsb' (8*k) 8 = 0 ↔ word.extractLsb' (8*k) 8 = byte := by
    rw [show diff = word ^^^ _ from rfl, BitVec.extractLsb'_xor, repeated_byte byte ⟨k,hk⟩]
    exact BitVec.xor_eq_zero_iff
  constructor
  · intro none k hk match_
    have done_ := (next_mark diff k hk fun j hj => none j (by omega)).mp (none k hk)
    exact done_ ((eqByte k hk).mpr match_)
  · intro none k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      apply (next_mark diff k hk fun j hj => ih j hj (by omega)).mpr
      exact fun match_ => none k hk ((eqByte k hk).mp match_)

#print axioms window_group_empty

private theorem preceding_byte (w : BitVec 64) (k : Nat) (hk : k < 7) :
    (w <<< 8).extractLsb' (8*(k+1)) 8 = w.extractLsb' (8*k) 8 := by
  ext i hi
  simp [hi, show 8*k + i < 64 by omega, show 8*(k+1) + i < 64 by omega,
    show ¬ 8*(k+1) + i < 8 by omega, show 8*(k+1) + i - 8 = 8*k + i by omega]

/-- Numbering lanes from the low end, a pair starts one lane above
    its second byte. A zero mismatch means both comparisons held. -/
theorem window_equal_pair_lane (word : BitVec 64) (a b : BitVec 8) (k : Nat) (hk : k < 7) :
    let left := a.setWidth 64 * ones
    let right := b.setWidth 64 * ones
    let wrong := (word ^^^ left) ||| ((word ^^^ right) <<< 8)
    (equalLanes wrong 0).extractLsb' (8*(k+1)+7) 1 = 1 ↔
      word.extractLsb' (8*(k+1)) 8 = a ∧ word.extractLsb' (8*k) 8 = b := by
  dsimp only
  rw [window_equal_lane _ _ _ (by omega), BitVec.extractLsb'_or, preceding_byte _ _ hk,
    BitVec.extractLsb'_xor, BitVec.extractLsb'_xor,
    repeated_byte a ⟨k+1, by omega⟩, repeated_byte b ⟨k, by omega⟩]
  exact BitVec.or_eq_zero_iff.trans (and_congr BitVec.xor_eq_zero_iff BitVec.xor_eq_zero_iff)

#print axioms window_equal_pair_lane

private def bits (get : Nat → Bool) (w : Nat) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin w => get i.val))).setWidth w

private theorem bits_at (get : Nat → Bool) (w i : Nat) (h : i < w) :
    (bits get w).getLsbD i = get i := by
  rw [bits, BitVec.getLsbD_setWidth, BitVec.getLsb_ofBoolListLE]
  simp [h, List.getD_eq_getElem?_getD]

-- A diagonal mask selects bit k of the replicated byte in lane k.
private def scatter (flags : BitVec 8) : BitVec 64 :=
  equalLanes (((~~~flags).setWidth 64 * ones) &&& 0x8040201008040201) 0

private theorem scatter_high : ∀ flags (k : Fin 8),
    (scatter flags).getLsbD (8*k.val+7) = flags.getLsbD k.val := by decide +kernel

private def gather (flags : BitVec 64) : BitVec 8 :=
  (flags * 0x0002040810204081).extractLsb' 56 8

private theorem gather_scatter : ∀ b, gather (scatter b) = b := by decide +kernel

private theorem low_lane_bit : ∀ (i : Fin 64), laneMask.getLsbD i.val = (i.val % 8 != 7) := by decide

private theorem lane_low (w : BitVec 64) (j : Nat) (hj : j < 64) (h : j % 8 ≠ 7) :
    (equalLanes w 0).getLsbD j = false := by
  have low : laneMask.getLsbD j = true := by rw [low_lane_bit ⟨j,hj⟩]; simp [h]
  dsimp [laneMask] at low
  unfold equalLanes
  rw [BitVec.getLsbD_not, BitVec.getLsbD_or]
  simp [low]

private theorem packed_lane (w : BitVec 64) (k : Nat) (hk : k < 8) :
    (gather (equalLanes w 0)).extractLsb' k 1 = (equalLanes w 0).extractLsb' (8*k+7) 1 := by
  let flags := bits (fun j => (equalLanes w 0).getLsbD (8*j+7)) 8
  have spread : scatter flags = equalLanes w 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases high : j % 8 = 7
    · have atLane := scatter_high flags ⟨j/8, by omega⟩
      simpa [flags, bits_at _ 8 _ (by omega : j / 8 < 8),
        show 8 * (j/8) + 7 = j by omega] using atLane
    · rw [scatter, lane_low _ _ hj high, lane_low _ _ hj high]
  rw [show gather (equalLanes w 0) = flags by rw [← spread, gather_scatter]]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  subst j
  simp [flags, bits_at _ _ _ hk]

/-- In the packed result, bit k marks a match of all three octets at lane k. -/
theorem window_triple_bit (x y z : BitVec 64) (a b c : BitVec 8) (k : Nat) (hk : k < 8) :
    let wrong := (x ^^^ (a.setWidth 64 * ones)) ||| (y ^^^ (b.setWidth 64 * ones)) ||| (z ^^^ (c.setWidth 64 * ones))
    (gather (equalLanes wrong 0)).extractLsb' k 1 = 1 ↔
      x.extractLsb' (8*k) 8 = a ∧ y.extractLsb' (8*k) 8 = b ∧ z.extractLsb' (8*k) 8 = c := by
  dsimp only
  rw [packed_lane _ _ hk, window_equal_lane _ _ _ hk]
  simp only [BitVec.extractLsb'_or, BitVec.extractLsb'_xor, repeated_byte a ⟨k,hk⟩,
    repeated_byte b ⟨k,hk⟩, repeated_byte c ⟨k,hk⟩]
  exact (BitVec.or_eq_zero_iff.trans (and_congr
    (BitVec.or_eq_zero_iff.trans (and_congr BitVec.xor_eq_zero_iff BitVec.xor_eq_zero_iff))
    BitVec.xor_eq_zero_iff)).trans and_assoc

#print axioms window_triple_bit

def main (args : List String) : IO Unit := do
  let [source, tape, entry] := args | throw (IO.userError "expected window source, tape and entry")
  let worker ← IO.ofExcept (prepareHostEntry (← Vive.Compiler.load source) entry)
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let parse := fun s : String => IO.ofExcept (s.toNat?.elim (.error s!"invalid {s}") Except.ok)
    let logical::first::size::child::childSize::index::width::ok::word::bytes ← (line.splitOn " ").mapM parse
      | throw (IO.userError "incomplete byte window")
    let raw := ByteArray.mk (bytes.map Nat.toUInt8).toArray
    let params := [logical,first,size,child,childSize,index,width].map (HostInput.word ∘ Nat.toUInt64)
    let (result,_) ← IO.ofExcept (worker.runObserved (.bytes raw :: params) 40000 {})
    unless result.fault.isNone && result.ok == (ok == 1) &&
        result.word == (if ok == 1 then some word.toUInt64 else none) &&
        result.allocationsAttempted == 1 && result.elementsHeld == 0 &&
        result.ownersCreated == result.ownersReleased.size do
      throw (IO.userError s!"window mismatch {line}: {repr result}")
    count := count + 1
  IO.println s!"{count} checked packed byte windows"

private abbrev from9 : BitVec 64 := 0x7777777777777777
private abbrev from14 : BitVec 64 := 0x7272727272727272

private def controls (w : BitVec 64) :=
  let bits := w &&& laneMask
  ((bits + from9) ^^^ (bits + from14)) &&& ~~~(laneMask ||| w)

private theorem control_lane (w : BitVec 64) (k : Fin 8) :
    (controls w).extractLsb' (8*k.val+7) 1 = 1 ↔
      let b := w.extractLsb' (8*k.val) 8
      b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 := by
  have constants : ∀ i : Fin 8, from9.extractLsb' (8*i.val) 8 = 119 ∧
      from14.extractLsb' (8*i.val) 8 = 114 := by decide
  rw [high_bit _ k, controls, BitVec.extractLsb'_and, BitVec.extractLsb'_xor, extract_not,
    BitVec.extractLsb'_or, add_lane _ from9 _ (by decide), add_lane _ from14 _ (by decide),
    BitVec.extractLsb'_and (x := w), byte_mask, (constants k).1, (constants k).2]
  generalize w.extractLsb' (8*k.val) 8 = b
  revert b
  decide

private def asciiSpaceLanes (w : BitVec 64) :=
  (controls w ||| equalLanes w 32) ^^^ equalLanes w 11

private theorem bitOrOne : ∀ (a b : BitVec 1), a ||| b = 1 ↔ a = 1 ∨ b = 1 := by decide
private theorem bitXorOne : ∀ (a b : BitVec 1), a ^^^ b = 1 ↔ ((a = 1) ↔ ¬(b = 1)) := by decide

/-- All eight lanes classify the five whitespace octets exactly; each lane
    covers arbitrary neighboring byte values. -/
theorem ascii_space_lane (word : BitVec 64) (k : Nat) (hk : k < 8) :
    (asciiSpaceLanes word).extractLsb' (8*k+7) 1 = 1 ↔
      word.extractLsb' (8*k) 8 = 9 ∨ word.extractLsb' (8*k) 8 = 10 ∨
      word.extractLsb' (8*k) 8 = 12 ∨ word.extractLsb' (8*k) 8 = 13 ∨
      word.extractLsb' (8*k) 8 = 32 := by
  rw [asciiSpaceLanes, BitVec.extractLsb'_xor, BitVec.extractLsb'_or, bitXorOne, bitOrOne,
    control_lane word ⟨k, hk⟩, window_equal_lane _ _ k hk, window_equal_lane _ _ k hk]
  generalize word.extractLsb' (8*k) 8 = b
  revert b
  decide

#print axioms ascii_space_lane

private theorem line_shift_lane (x : BitVec 64) (skip index : Nat) :
    (x >>> skip).extractLsb' index 1 = x.extractLsb' (skip + index) 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_add]

/-- A selected forward bit inside the clipped width identifies an LF from
    this input range, even when the word also covers later owner bytes. -/
theorem line_forward_lane (word : BitVec 64) (count width lane : Nat)
    (fits : width ≤ count) (withinWord : width ≤ 8) (selected : lane < width)
    (hit : (equalLanes word 10).extractLsb' (8*(7-lane)+7) 1 = 1) :
    lane < count ∧ word.extractLsb' (8*(7-lane)) 8 = 10 :=
  ⟨by omega, (window_equal_lane word 10 _ (by omega)).mp hit⟩

/-- Shifting away the bytes after a reverse window changes its bit positions
    without changing the matched octet. The reported index remains inside
    the chosen suffix of the input range. -/
theorem line_reverse_lane (word : BitVec 64) (count width fromBack : Nat)
    (fits : width ≤ count) (withinWord : width ≤ 8) (selected : fromBack < width)
    (hit : ((equalLanes word 10) >>> (8*(8-width))).extractLsb' (8*fromBack+7) 1 = 1) :
    count-width ≤ count-1-fromBack ∧ count-1-fromBack < count ∧
      word.extractLsb' (8*(8-width+fromBack)) 8 = 10 := by
  rw [line_shift_lane] at hit
  have pos : 8*(8-width) + (8*fromBack+7) = 8*(8-width+fromBack)+7 := by omega
  rw [pos] at hit
  exact ⟨by omega, by omega, (window_equal_lane word 10 _ (by omega)).mp hit⟩

#print axioms line_forward_lane
#print axioms line_reverse_lane

private def unicodeAsciiWhite (word : BitVec 64) : BitVec 64 :=
  asciiSpaceLanes word ^^^ equalLanes word 11

private def unicodeAsciiWhiteByte (b : BitVec 8) : Prop :=
  (b = 9 ∨ b = 10 ∨ b = 12 ∨ b = 13 ∨ b = 32) ∨ b = 11

private abbrev byteHighs : BitVec 64 := 0x8080808080808080

private theorem byteHighs_lane : ∀ (k : Fin 8),
    byteHighs.extractLsb' (8*k.val+7) 1 = 1 := by decide

private theorem singleXorOne : ∀ (x : BitVec 1), x ^^^ 1 = 1 ↔ ¬ x = 1 := by decide

private theorem unicode_ascii_white_lane (word : BitVec 64) (k : Fin 8) :
    (unicodeAsciiWhite word).extractLsb' (8*k.val+7) 1 = 1 ↔
    unicodeAsciiWhiteByte (word.extractLsb' (8*k.val) 8) := by
  simp only [unicodeAsciiWhite, unicodeAsciiWhiteByte, BitVec.extractLsb'_xor, bitXorOne,
    ascii_space_lane _ _ k.isLt, window_equal_lane _ _ _ k.isLt]
  generalize word.extractLsb' (8*k.val) 8 = b
  revert b
  decide

/-- The scan must stop on every byte except the six ASCII Unicode whitespace bytes. -/
theorem unicode_trim_stop_lane (word : BitVec 64) (k : Fin 8) :
    (unicodeAsciiWhite word ^^^ byteHighs).extractLsb' (8*k.val+7) 1 = 1 ↔
    ¬ unicodeAsciiWhiteByte (word.extractLsb' (8*k.val) 8) := by
  rw [BitVec.extractLsb'_xor, byteHighs_lane, singleXorOne]
  exact not_congr (unicode_ascii_white_lane word k)

/-- Every byte of a multibyte UTF-8 scalar stays on the scalar decoding path. -/
theorem unicode_trim_stops_on_non_ascii (word : BitVec 64) (k : Fin 8)
    (nonAscii : 128 ≤ (word.extractLsb' (8*k.val) 8).toNat) :
    (unicodeAsciiWhite word ^^^ byteHighs).extractLsb' (8*k.val+7) 1 = 1 := by
  apply (unicode_trim_stop_lane word k).mpr
  have ascii : ∀ b : BitVec 8, unicodeAsciiWhiteByte b → b.toNat < 128 := by
    intro b h
    rcases h with (h | h | h | h | h) | h <;> subst b <;> decide
  exact fun hit => (Nat.not_lt_of_ge nonAscii) (ascii _ hit)

#print axioms unicode_trim_stop_lane
#print axioms unicode_trim_stops_on_non_ascii

private abbrev splitLane (lane : Nat) : Nat := 8 * (7-lane) + 7

private theorem one_bit_set : ∀ (v : BitVec 1), v = 1 ↔ v.getLsbD 0 = true := by decide

/-- After a separator in byte used, a pending bit belongs to the same
    original byte as it did before the two shifts. -/
theorem split_buffer_keeps_lane (mask : BitVec 64) (used lane : Nat) (fits : used+1+lane < 8) :
    (((mask <<< (8*used)) <<< 8).getLsbD (splitLane lane)) =
      mask.getLsbD (splitLane (used+1+lane)) := by
  let i := splitLane lane
  change ((mask <<< (8*used)) <<< 8).getLsbD i = _
  have first : i < 64 := by dsimp [i,splitLane]; omega
  have whole : ¬ i < 8 := by dsimp [i,splitLane]; omega
  have rest : i-8 < 64 := by omega
  have consumed : ¬ i-8 < 8*used := by dsimp [i,splitLane]; omega
  have original : i-8-8*used = splitLane (used+1+lane) := by dsimp [i,splitLane]; omega
  have bounded : splitLane (used+1+lane) < 64 := by dsimp [splitLane]; omega
  simp [BitVec.getLsbD_shiftLeft,first,whole,rest,consumed,original,bounded]

/-- No bit from beyond the original eight-byte window can become a hit. -/
theorem split_buffer_drops_lane (mask : BitVec 64) (used lane : Nat)
    (inWord : lane < 8) (outside : 8 ≤ used+1+lane) :
    (((mask <<< (8*used)) <<< 8).getLsbD (splitLane lane)) = false := by
  let i := splitLane lane
  change ((mask <<< (8*used)) <<< 8).getLsbD i = false
  have first : i < 64 := by dsimp [i,splitLane]; omega
  by_cases short : i < 8
  · simp [BitVec.getLsbD_shiftLeft,first,short]
  · have finished : i-8 < 8*used := by dsimp [i,splitLane] at *; omega
    simp [BitVec.getLsbD_shiftLeft,first,short,finished]

/-- A surviving delimiter bit identifies the byte in the original word. -/
theorem split_buffer_match (word : BitVec 64) (needle : BitVec 8) (used lane : Nat)
    (fits : used+1+lane < 8) :
    (((equalLanes word needle <<< (8*used)) <<< 8).getLsbD (splitLane lane) = true) ↔
      word.extractLsb' (8*(7-(used+1+lane))) 8 = needle := by
  rw [split_buffer_keeps_lane _ _ _ fits,
      ← window_equal_lane word needle (7-(used+1+lane)) (by omega),
      one_bit_set, BitVec.getLsbD_extractLsb']
  simp [splitLane]

#print axioms split_buffer_keeps_lane
#print axioms split_buffer_drops_lane
#print axioms split_buffer_match
