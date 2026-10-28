import Vive.Values.CopyBytes.Fields
import Vive.Values.CopyBytes.Writes

/-! Field stores and the committed prefix of a checked copy loop. -/
namespace Vive.Values.CopyBytes
open Reference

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
