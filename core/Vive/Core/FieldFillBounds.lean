-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.RepeatedStoreBounds
import Vive.Core.Optimize.Loops.Bulk

/-! Fixed-size chunks of a repeated field may overlap at field boundaries. -/
namespace Vive.Core.RepeatedStores.FieldFill
open CopyBytes Reference Loops.Ordered.FillInput

private theorem overwrite (b : ByteArray) (f : Nat → UInt8) (h : i < n) :
    (writeBytes b start f n).set! (start+i) (f i) = writeBytes b start f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [writeBytes]
    by_cases e : i = n
    · subst i
      simp [ByteArray.set!,Array.set!_eq_setIfInBounds]
    · have swap (c : ByteArray) : (c.set! (start+n) (f n)).set! (start+i) (f i) =
          (c.set! (start+i) (f i)).set! (start+n) (f n) := by
        simp only [ByteArray.set!,Array.set!_eq_setIfInBounds]
        rw [Array.setIfInBounds_comm (f n) (f i) (by omega)]
      rw [swap,ih (by omega)]

private theorem overlay (b : ByteArray) (f : Nat → UInt8) (joins : offset ≤ written) :
    writeBytes (writeBytes b start f written) (start+offset) (fun i => f (offset+i)) k =
      writeBytes b start f (max written (offset+k)) := by
  induction k with
  | zero => simp [writeBytes, Nat.max_eq_left joins]
  | succ k ih =>
    rw [writeBytes,ih,Nat.add_assoc]
    by_cases h : offset+k < written
    · rw [Nat.max_eq_left (by omega), Nat.max_eq_left (by omega), overwrite b f h]
    · rw [Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
      rfl

def fieldByte (layout : ByteLayout) (word : UInt64) (i : Nat) : UInt8 :=
  (word >>> (layout.shiftAt (i % layout.bytes)).toUInt64).toUInt8

theorem zero_lane (l : ByteLayout) (i : Nat) : fieldByte l 0 i = 0 := by
  simp [fieldByte]

/-- Copy a periodic byte pattern in field order, starting on the first lane. -/
def paint (v : ByteView) (w : UInt64) (layout : ByteLayout) (first bytes : Nat) (m : Memory) : Memory :=
  let data := writeBytes m.regions[v.region]! (v.start+first) (fieldByte layout w) bytes
  {m with regions := m.regions.set! v.region data}

private theorem paint_zero (v : ByteView) : paint v w l first 0 m = m := by
  unfold paint
  by_cases h : v.region < m.regions.size
  · simp [writeBytes,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,getElem!_pos m.regions v.region h]
  · simp [writeBytes,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

theorem paint_join (v : ByteView) (l : ByteLayout) (aligned : offset % l.bytes = 0)
    (joins : offset ≤ written) (reaches : written ≤ offset+k) :
    paint v w l (first+offset) k (paint v w l first written m) = paint v w l first (offset+k) m := by
  have phase : (fun i => fieldByte l w (offset+i)) = fieldByte l w := by
    funext i
    simp only [fieldByte]
    rw [Nat.add_mod,aligned,Nat.zero_add,Nat.mod_mod]
  have bytes := overlay m.regions[v.region]! (fieldByte l w) joins (start := v.start+first) (k := k)
  rw [phase,Nat.max_eq_right reaches,Nat.add_assoc] at bytes
  by_cases h : v.region < m.regions.size
  · simp [paint,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h] at *
    rw [bytes]
  · simp [paint,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

private theorem field (l : ByteLayout) :
    writeField v m first w l = paint v w l first l.bytes m := by
  cases l <;> simp [writeField, paint, ByteLayout.bytes, writeBytes, fieldByte]

theorem fill_eq_paint (l : ByteLayout) :
    fill v w l n first m = paint v w l first (n*l.bytes) m := by
  induction n generalizing m first with
  | zero => simp [fill,paint_zero]
  | succ n ih =>
    rw [fill,ih,field,paint_join v l (by simp) (by omega) (by omega),Nat.succ_mul,Nat.add_comm l.bytes]

private theorem writes_comm (b : ByteArray) (apart : start+n ≤ next) (f g : Nat → UInt8) :
    writeBytes (writeBytes b next g k) start f n = writeBytes (writeBytes b start f n) next g k := by
  have single (a : ByteArray) (i : Nat) (v : UInt8) (h : i < next) :
      (writeBytes a next g k).set! i v = writeBytes (a.set! i v) next g k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [writeBytes,writeBytes,←ih]
      simp only [ByteArray.set!,Array.set!_eq_setIfInBounds]
      rw [Array.setIfInBounds_comm (g k) v (by omega)]
  induction n with
  | zero => rfl
  | succ n ih => rw [writeBytes,ih (by omega),single _ _ _ (by omega),writeBytes]

private theorem paint_comm (v : ByteView) (l : ByteLayout) :
    paint v w l first n (paint v w l (first+n) k m) = paint v w l (first+n) k (paint v w l first n m) := by
  by_cases h : v.region < m.regions.size
  · simp [paint,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]
    rw [writes_comm _ (by omega)]
  · simp [paint,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

/-- Apply the same reference stores from the high address down. -/
def descendingFill (v : ByteView) (w : UInt64) (l : ByteLayout) (first : Nat) : Nat → Memory → Memory
  | 0, m => m
  | n+1, m => descendingFill v w l first n (writeField v m (first+n*l.bytes) w l)

theorem descendingFill_eq_paint (l : ByteLayout) :
    descendingFill v w l first n m = paint v w l first (n*l.bytes) m := by
  induction n generalizing m with
  | zero => simp [descendingFill,paint_zero]
  | succ n ih =>
    rw [descendingFill,ih,field,paint_comm,paint_join v l (by simp) (by omega) (by omega),Nat.succ_mul]

/-- A block consists of adjacent copies of one repeated pattern. -/
def copyPatterns (v : ByteView) (w : UInt64) (l : ByteLayout) (first : Nat) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => copyPatterns v w l (first+patternBytes) (paint v w l first patternBytes m) n

private theorem copyPatterns_eq (enabled : patternBytes % l.bytes = 0) :
    copyPatterns v w l first m n = paint v w l first (n*patternBytes) m := by
  induction n generalizing first m with
  | zero => simp [copyPatterns,paint_zero]
  | succ n ih =>
    rw [copyPatterns,ih,paint_join v l enabled (by omega) (by omega),Nat.succ_mul,Nat.add_comm patternBytes]

/-- After the current block, advance a full block or back up the final block
    far enough that it ends at the exact end of the fitted span. -/
def blocked (v : ByteView) (w : UInt64) (l : ByteLayout) (first bytes : Nat) (m : Memory) : Memory :=
  if bytes < blockBytes then paint v w l first bytes m
  else
    let updated := copyPatterns v w l first m copiesPerBlock
    if bytes = blockBytes then updated
    else
      let step := min blockBytes (bytes-blockBytes)
      blocked v w l (first+step) (bytes-step) updated
termination_by bytes
decreasing_by have : blockBytes > 0 := by decide
              omega

private theorem blocked_eq (enabled : patternBytes % l.bytes = 0) (aligned : bytes % l.bytes = 0) :
    blocked v w l first bytes m = paint v w l first bytes m := by
  induction bytes using Nat.strongRecOn generalizing first m with
  | ind bytes ih =>
    rw [blocked]
    split
    · rfl
    · rw [copyPatterns_eq enabled]
      split
      · subst bytes; rfl
      · have positive : blockBytes > 0 := by decide
        let step := min blockBytes (bytes-blockBytes)
        have phase : step % l.bytes = 0 ∧ (bytes-step) % l.bytes = 0 := by
          dsimp [step]
          cases l <;> simp only [ByteLayout.bytes,blockBytes,patternBytes,copiesPerBlock] at * <;> omega
        change blocked v w l (first+step) (bytes-step) (paint v w l first blockBytes m) = _
        rw [ih _ (by dsimp [step]; omega) phase.2,
          paint_join v l phase.1 (by dsimp [step]; omega) (by dsimp [step]; omega),
          show step+(bytes-step)=bytes by dsimp [step]; omega]

/-- Replacing a fitted run of reference stores by the fixed copies in
    `repeatField` gives the same memory, including the overlap at the tail. -/
theorem blocked_eq_fill (enabled : patternBytes % l.bytes = 0) :
    blocked v w l first (count*l.bytes) m = fill v w l count first m := by
  rw [blocked_eq enabled (by simp),fill_eq_paint]

theorem blocked_eq_descendingFill (enabled : patternBytes % l.bytes = 0) :
    blocked v w l first (count*l.bytes) m = descendingFill v w l first count m := by
  rw [blocked_eq enabled (by simp),descendingFill_eq_paint]

end Vive.Core.RepeatedStores.FieldFill
