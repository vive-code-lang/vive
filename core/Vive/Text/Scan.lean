-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Text

/-- Read one scalar at a UTF-8 boundary. -/
@[inline] def scalarAt (s : String) (i : Nat) : Char :=
  if h : s.atEnd ⟨i⟩ then s.get ⟨i⟩ else s.get' ⟨i⟩ h

/-- Byte offset at the end of the maximal prefix accepted by `p`. -/
@[specialize] def scan (s : String) (p : Char → Bool) (i : Nat := 0) : Nat :=
  if h : s.atEnd ⟨i⟩ then i
  else if p (s.get' ⟨i⟩ h) then scan s p (s.next' ⟨i⟩ h).byteIdx else i
termination_by s.utf8ByteSize - i
decreasing_by exact Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true h)) (String.lt_next s ⟨i⟩)

inductive ByteStep where
  | next
  | stop
  | decode

/-- Advancing over or stopping at a byte must agree with the whole reader. -/
def ByteReader (s : String) (step : UInt8 → ByteStep) (read : Nat → Nat) :=
  ∀ i, read i = if h : i < s.utf8ByteSize then
      match step (s.getUtf8Byte i h) with
      | .next => read (i+1)
      | .stop => i
      | .decode => read i
    else i

private theorem nextByte {i stop : UInt32} (live : i < stop) : (i+1).toNat = i.toNat+1 := by
  rw [UInt32.toNat_add]
  change (i.toNat + 1) % UInt32.size = i.toNat + 1
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (UInt32.lt_iff_toNat_lt.mp live) stop.toNat_lt_size)

@[specialize] private def prefixLoop (s : String) (step : UInt8 → ByteStep) (read : Nat → Nat)
    (ok : ByteReader s step read) (stop : UInt32) (extent : stop.toNat = s.utf8ByteSize) (i : UInt32) :
    {j : Nat // j = read i.toNat} :=
  if h : i < stop then
    have pos : i.toNat < s.utf8ByteSize := extent ▸ UInt32.lt_iff_toNat_lt.mp h
    match action : step (s.getUtf8Byte i.toNat pos) with
    | .next =>
      let next := prefixLoop s step read ok stop extent (i+1)
      ⟨next.val, next.property.trans (by rw [nextByte h, ok i.toNat, dif_pos pos, action])⟩
    | .stop => ⟨i.toNat, by rw [ok i.toNat, dif_pos pos, action]⟩
    | .decode => ⟨read i.toNat,rfl⟩
  else ⟨i.toNat, by rw [ok i.toNat,dif_neg (by simpa [UInt32.lt_iff_toNat_lt,extent] using h)]⟩
termination_by stop.toNat - i.toNat
decreasing_by rw [nextByte h]; exact Nat.sub_lt_sub_left (UInt32.lt_iff_toNat_lt.mp h) (Nat.lt_succ_self _)

/-- Use unboxed offsets while the next byte decides the read. Input sizes
    and positions that do not fit in 32 bits keep the original reader. -/
@[inline] def scanPrefix (s : String) (step : UInt8 → ByteStep) (read : Nat → Nat) (ok : ByteReader s step read)
    (i : Nat) : {j : Nat // j = read i} :=
  let stop := UInt32.ofNat s.utf8ByteSize
  let pos := UInt32.ofNat i
  if fits : stop.toNat = s.utf8ByteSize ∧ pos.toNat = i then
    let j := prefixLoop s step read ok stop fits.1 pos
    ⟨j.val,j.property.trans (congrArg read fits.2)⟩
  else ⟨read i,rfl⟩

@[inline] private def scalarStep (p : Char → Bool) (b : UInt8) : ByteStep :=
  if b < 128 then if p (Char.ofUInt8 b) then .next else .stop else .decode

private theorem scalarReader (s : String) (p : Char → Bool) : ByteReader s (scalarStep p) (@scan s p) := by
  intro i
  by_cases h : i < s.utf8ByteSize
  · rw [dif_pos h]
    by_cases ascii : s.getUtf8Byte i h < 128
    · have size : (Char.ofUInt8 (s.getUtf8Byte i h)).utf8Size = 1 := by
        rw [Char.utf8Size, if_pos]
        exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt_succ (UInt8.lt_iff_toNat_lt.mp ascii))
      rw [scan.eq_1 s p i]
      simp only [h,scalarAt,scalarStep,ascii,dite_true,ite_true,size]
      split <;> rfl
    · simp only [scalarStep,ascii,ite_false]
  · rw [scan.eq_1, dif_neg h, dif_neg h]

@[specialize] private def scanBytes (s : String) (p : Char → Bool) (i : Nat) :=
  (scanPrefix s (scalarStep p) (@scan s p) (scalarReader s p) i).val

@[csimp] private theorem scan_eq : @scan = scanBytes := by
  funext s p i
  exact (scanPrefix ..).property.symm

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.extract 0 ⟨scan s (· != delimiter)⟩

end Vive.Text
