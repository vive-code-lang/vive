import Vive.Values.Reference.Operations

/-! Byte identity and the committed prefix of a checked copy loop. -/
namespace Vive.Values.CopyBytes
open Reference

set_option maxHeartbeats 4000000 in
/-- A load followed by a store in the same layout preserves each source byte. -/
theorem lane_roundtrip (view : ByteView) (m : Memory) (i lane : Nat) (layout : ByteLayout)
    (inside : lane < layout.bytes) :
    (view.wordAt m i layout >>> (layout.shiftAt lane).toUInt64).toUInt8 =
      m.regions[view.region]![view.start + i + lane]! := by
  have small : lane < 8 := by cases layout <;> simp [ByteLayout.bytes] at inside <;> omega
  have choices : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  rcases choices with h | h | h | h | h | h | h | h <;> subst lane <;> cases layout <;>
    simp [ByteLayout.bytes] at inside
  all_goals simp [ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]
  all_goals apply UInt8.toBitVec_inj.mp
  all_goals simp only [UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt8.toBitVec_or]
  all_goals apply BitVec.eq_of_getLsbD_eq; intro bit bound
  all_goals
    have bits : bit=0 ∨ bit=1 ∨ bit=2 ∨ bit=3 ∨ bit=4 ∨ bit=5 ∨ bit=6 ∨ bit=7 := by omega
    rcases bits with h|h|h|h|h|h|h|h <;> subst bit <;>
      simp [BitVec.ushiftRight_eq',BitVec.shiftLeft_eq',BitVec.getLsbD_setWidth,← BitVec.getLsbD_eq_getElem]

private theorem shifted_lt (b : UInt8) {shift bits : Nat} (inside : 8+shift ≤ bits) :
    (b.toNat <<< shift) % 2^64 < 2^bits := by
  apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
  rw [Nat.shiftLeft_eq]
  calc
    b.toNat * 2^shift < 2^8 * 2^shift := Nat.mul_lt_mul_of_pos_right (UInt8.toNat_lt _) (Nat.two_pow_pos _)
    _ = 2^(8+shift) := (Nat.pow_add ..).symm
    _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) inside

private theorem unshifted_lt (b : UInt8) {bits : Nat} (inside : 8 ≤ bits) : b.toNat < 2^bits :=
  Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by decide) inside)

theorem value_fits (view : ByteView) (m : Memory) (i : Nat) (layout : ByteLayout) :
    view.wordAt m i layout ≤ layout.maxValue := by
  have max : layout.maxValue.toNat + 1 = 2^(8*layout.bytes) := by cases layout <;> decide
  apply UInt64.le_iff_toNat_le.mpr
  suffices (view.wordAt m i layout).toNat < 2^(8*layout.bytes) by omega
  cases layout
  case u64le => exact UInt64.toNat_lt _
  case u64be => exact UInt64.toNat_lt _
  all_goals simp [ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]
  case u8 => exact UInt8.toNat_lt _
  case u16le => exact Nat.or_lt_two_pow (unshifted_lt (bits := 16) _ (by decide)) (shifted_lt _ (by decide))
  case u16be => exact Nat.or_lt_two_pow (shifted_lt (bits := 16) _ (by decide)) (unshifted_lt _ (by decide))
  case u24le => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (unshifted_lt (bits := 24) _ (by decide))
    (shifted_lt _ (by decide))) (shifted_lt _ (by decide))
  case u24be => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (shifted_lt (bits := 24) _ (by decide))
    (shifted_lt _ (by decide))) (unshifted_lt _ (by decide))
  case u32le => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (unshifted_lt (bits := 32) _ (by decide)) (shifted_lt _ (by decide))) (shifted_lt _ (by decide))) (shifted_lt _ (by decide))
  case u32be => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (shifted_lt (bits := 32) _ (by decide)) (shifted_lt _ (by decide))) (shifted_lt _ (by decide))) (unshifted_lt _ (by decide))
  case u48le | u48be =>
    refine Nat.or_lt_two_pow (n := 48) (Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_) ?_
    all_goals first | exact shifted_lt (bits := 48) _ (by decide) | exact unshifted_lt (bits := 48) _ (by decide)

def writeBytes (data : ByteArray) (start : Nat) (byte : Nat → UInt8) : Nat → ByteArray
  | 0 => data
  | len+1 => (writeBytes data start byte len).set! (start + len) (byte len)

/-- Write a field's original source bytes in address order. -/
def copyField (src dst : ByteView) (m : Memory) (i width : Nat) : Memory :=
  let source := m.regions[src.region]!
  let data := writeBytes m.regions[dst.region]! (dst.start+i) (fun j => source[src.start+i+j]!) width
  {m with regions := m.regions.set! dst.region data}

/-- The reference store of the word just read has the same byte effect as a
    field copy. If the destination is short, that entire field stays untouched. -/
theorem store_field (src dst : ByteView) (get : readByteView s owner = .ok dst)
    (index : readArg s idx = .ok i) (val : readArg s a = .ok (src.wordAt m i.toNat layout)) :
    runOp policy s m (.byteStore owner idx a layout) =
      if i.toNat + layout.bytes ≤ dst.length then
        .ok ⟨true,s,copyField src dst m i.toNat layout.bytes⟩ else .ok ⟨false,s,m⟩ := by
  by_cases room : i.toNat + layout.bytes ≤ dst.length
  · rw [if_pos room]
    have fits : ¬ src.wordAt m i.toNat layout > layout.maxValue := UInt64.not_lt.mpr (value_fits ..)
    simp only [runOp,get,index,val,bind,Except.bind,decide_eq_false (Nat.not_lt.mpr room),
      decide_eq_false fits,Bool.false_or,Bool.false_eq_true,if_false]
    cases layout <;> simp [copyField,writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',
      List.range',Id.run,bind,pure,Except.pure,Except.bind,lane_roundtrip]
  · simp [runOp,get,index,val,room,Nat.lt_of_not_ge room,bind,Except.bind,pure,Except.pure]

private def whole (width n : Nat) := n / width * width

/-- A short destination commits only complete wide fields until the byte tail. -/
def committed (width n capacity : Nat) :=
  if capacity < whole width n then whole width capacity else min n capacity

private theorem whole_add (pos : 0 < width) :
    whole width (n + width) = whole width n + width := by
  simp [whole,Nat.add_div_right _ pos,Nat.add_mul]

private theorem committed_wide (pos : 0 < width) :
    committed width (n+width) (m+width) = committed width n m + width := by
  simp only [committed,whole_add pos,Nat.add_lt_add_iff_right,Nat.add_min_add_right]
  split <;> rfl

private theorem committed_tail (short : n < width) : committed width n m = min n m := by
  simp [committed,whole,Nat.div_eq_of_lt short]

/-- Each constructor models a checked source read followed by a destination
    store. A refused store commits no bytes from that field. -/
inductive Steps (w : Nat) : Nat → Nat → Nat → Bool → Prop where
  | empty (m) : Steps w 0 m 0 true
  | byteRefused (h : 0 < n) (small : n < w) : Steps w n 0 0 false
  | byte (small : n+1 < w) : Steps w n m k ok → Steps w (n+1) (m+1) (k+1) ok
  | wordRefused (inside : w ≤ n) (short : m < w) : Steps w n m 0 false
  | word : Steps w n m k ok → Steps w (n+w) (m+w) (k+w) ok

theorem Steps.result (pos : 0 < w) (steps : Steps w n m k ok) :
    k = committed w n m ∧ ok = decide (n ≤ m) := by
  induction steps with
  | empty => simp [committed_tail pos]
  | byteRefused nz small => simp [committed_tail small, Nat.ne_of_gt nz]
  | @byte n m k ok small _ ih =>
    rw [committed_tail small, Nat.succ_min_succ]
    rw [committed_tail (show n < w by omega)] at ih
    exact ⟨by omega,by simpa using ih.2⟩
  | @wordRefused n m wide short =>
    have h : whole w n = whole w (n-w) + w := by
      conv => lhs; rw [show n = (n-w)+w by omega]
      exact whole_add pos
    rw [committed,if_pos (show m < whole w n by omega)]
    simp [whole,Nat.div_eq_of_lt short,show ¬ n ≤ m by omega]
  | word _ ih =>
    rw [committed_wide pos]
    exact ⟨by omega,by simpa using ih.2⟩

theorem steps_exist (pos : 0 < w) (n m : Nat) :
    Steps w n m (committed w n m) (decide (n ≤ m)) := by
  suffices ∃ k ok, Steps w n m k ok by
    obtain ⟨k,ok,steps⟩ := this
    obtain ⟨rfl,rfl⟩ := steps.result pos
    exact steps
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n; exact ⟨0,true,Steps.empty m⟩
    by_cases small : n < w
    · cases m with
      | zero => exact ⟨0,false,.byteRefused (by omega) small⟩
      | succ m =>
        cases n with
        | zero => contradiction
        | succ n =>
          obtain ⟨k,ok,tail⟩ := ih n (by omega) m
          exact ⟨k+1,ok,.byte small tail⟩
    · by_cases short : m < w
      · exact ⟨0,false,.wordRefused (by omega) short⟩
      · obtain ⟨k,ok,tail⟩ := ih (n-w) (by omega) (m-w)
        exact ⟨k+w,ok,by simpa [Nat.sub_add_cancel (show w ≤ n by omega),
          Nat.sub_add_cancel (show w ≤ m by omega)] using Steps.word tail⟩

end Vive.Values.CopyBytes
