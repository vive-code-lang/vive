-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Marked
import Vive.Core.Reference.Library.UTF8.Model

/-! The prefix ends at the first high bit, or the end of the view.
    A group OR preserves every high bit of its complete words. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Bytes.Lanes

def seek (r : Request) (start : Nat) : Nat → Nat
  | 0 => start
  | n+1 => if (r.data start).toNat<128 then seek r (start+1) n else start

def stop (r : Request) := seek r 0 r.len

private theorem found (r : Request) (a n : Nat) :
    let p := seek r a n
    a≤p ∧ p≤a+n ∧ (∀ j, a≤j → j<p → (r.data j).toNat<128) ∧ (p<a+n → 128≤(r.data p).toNat) := by
  induction n generalizing a with
  | zero => simp [seek]; omega
  | succ n ih =>
    dsimp only; rw [seek]; split
    · obtain ⟨lo,hi,clean,last⟩ := ih (a+1)
      refine ⟨by omega,by omega,?_,fun h => last (by omega)⟩
      intro j le lt
      by_cases same : j=a
      · subst j; assumption
      · exact clean j (by omega) lt
    · refine ⟨by omega,by omega,fun _ _ _ => by omega,fun _ => by omega⟩

theorem limit (r : Request) : stop r ≤ r.len := by simpa [stop] using (found r 0 r.len).2.1
theorem before (h : j<stop r) : (r.data j).toNat<128 := (found r 0 r.len).2.2.1 _ (by omega) h
theorem atEnd (h : stop r<r.len) : 128≤(r.data (stop r)).toNat := (found r 0 r.len).2.2.2 (by simpa [stop] using h)

def plain (r : Request) (a n : Nat) := ∀ j<n, (r.data (a+j)).toNat<128

theorem span (fits : a+n≤r.len) (prefix_ : a≤stop r) : plain r a n ↔ a+n≤stop r := by
  constructor
  · intro all
    apply Nat.le_of_not_gt; intro beyond
    have high := atEnd (r:=r) (by omega)
    have low := all (stop r-a) (by omega)
    rw [show a+(stop r-a)=stop r by omega] at low
    omega
  · exact fun ok _ h => before (by omega)

def wordAt (r : Request) (a : Nat) := r.view.wordAt r.mem a .u64le
def fold (r : Request) (a : Nat) : Nat → UInt64
  | 0 => 0
  | k+1 => fold r a k ||| wordAt r (a+8*k)

theorem marked (r : Request) (a : Nat) (lt : j<8) :
    flag (wordAt r a) j = decide (128≤(r.data (a+j)).toNat) := by
  rw [flag,mark_eq,asShift _ lt]
  have entry := CopyBytes.lane_roundtrip r.view r.mem a j .u64le lt
  change (wordAt r a >>> (Endian.bits j).toUInt64).toUInt8 = _ at entry
  simp [entry,Request.data,Bytes.byte,Nat.add_assoc]

theorem wordClear (r : Request) (a : Nat) :
    wordAt r a &&& Bytes.Lanes.high=0 ↔ plain r a 8 := by
  rw [clear]; constructor
  · intro ok j h
    have e := ok j h
    rw [marked r a h] at e
    exact Nat.lt_of_not_ge (of_decide_eq_false e)
  · intro ok j h
    rw [marked r a h]
    exact decide_eq_false (Nat.not_le.mpr (ok j h))

theorem wordHit (r : Request) (a : Nat) (fits : a+8≤r.len) (start : a≤stop r) (hit : stop r<a+8) :
    (Vive.BitEnd.low.count (wordAt r a &&& Bytes.Lanes.high)).toNat/8=stop r-a := by
  apply firstByte _ (by omega)
  · rw [marked _ _ (by omega),show a+(stop r-a)=stop r by omega]
    exact decide_eq_true (atEnd (by omega))
  · intro j h
    rw [marked _ _ (by omega)]
    exact decide_eq_false (Nat.not_le.mpr (before (by omega)))

theorem foldClear (r : Request) (a k : Nat) :
    fold r a k &&& Bytes.Lanes.high=0 ↔ plain r a (8*k) := by
  induction k with
  | zero => simp [fold,plain]
  | succ k ih =>
    rw [fold,clear]
    have both : (∀ j<8, flag (fold r a k ||| wordAt r (a+8*k)) j=false) ↔
        (∀ j<8, flag (fold r a k) j=false) ∧ (∀ j<8, flag (wordAt r (a+8*k)) j=false) := by
      simp only [flag_or,Bool.or_eq_false_iff]; constructor
      · exact fun h => ⟨fun j lt => (h j lt).1,fun j lt => (h j lt).2⟩
      · exact fun h j lt => ⟨h.1 j lt,h.2 j lt⟩
    rw [both,←clear,←clear,ih,wordClear]
    constructor
    · rintro ⟨left,right⟩ j lt
      by_cases h : j<8*k
      · exact left j h
      rw [show a+j=a+8*k+(j-8*k) by omega]
      exact right _ (by omega)
    · intro h
      exact ⟨fun j lt => h j (by omega),fun j lt => by rw [Nat.add_assoc]; exact h _ (by omega)⟩

end Vive.Core.Reference.Library.UTF8.ASCII
