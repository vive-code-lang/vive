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

/-- A byte may finish the read or leave the same result at the next offset. -/
inductive ByteStep (read : Nat → σ → α) (i : Nat) (state : σ) where
  | next (s : σ) (h : read (i+1) s = read i state)
  | stop (a : α) (h : a = read i state)

private theorem nextByte {i stop : UInt32} (live : i < stop) : (i+1).toNat = i.toNat+1 := by
  rw [UInt32.toNat_add]
  change (i.toNat + 1) % UInt32.size = i.toNat + 1
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (UInt32.lt_iff_toNat_lt.mp live) stop.toNat_lt_size)

/-- Use unboxed offsets when the range fits. Each step preserves the specified read. -/
@[inline] def byteScan (last : Nat) (read : Nat → σ → α)
    (step : ∀ i, i < last → ∀ s, ByteStep read i s)
    (past : ∀ i, ¬ i < last → ∀ s, {a // a = read i s}) (i : Nat) (s : σ) : {a // a = read i s} :=
  let stop := UInt32.ofNat last
  let pos := UInt32.ofNat i
  if fits : stop.toNat = last ∧ pos.toNat = i then
    let j := loop stop fits.1 pos s
    ⟨j.val,j.property.trans (by rw [fits.2])⟩
  else ⟨read i s,rfl⟩
where
  @[specialize] loop (stop : UInt32) (extent : stop.toNat = last) (i : UInt32) (s : σ) :
      {a // a = read i.toNat s} :=
    if h : i < stop then
      match step i.toNat (extent ▸ UInt32.lt_iff_toNat_lt.mp h) s with
      | .next u next =>
        let j := loop stop extent (i+1) u
        ⟨j.val,j.property.trans (by rwa [nextByte h])⟩
      | .stop a eq => ⟨a,eq⟩
    else past _ (by simpa [UInt32.lt_iff_toNat_lt,extent] using h) s
  termination_by stop.toNat - i.toNat
  decreasing_by rw [nextByte h]; exact Nat.sub_lt_sub_left (UInt32.lt_iff_toNat_lt.mp h) (Nat.lt_succ_self _)

@[inline] private def scalarStep (s : String) (p : Char → Bool) (i : Nat) (h : i < s.utf8ByteSize) (u : Unit) :
    ByteStep (fun n _ => scan s p n) i u :=
  have live : ¬ s.atEnd ⟨i⟩ := fun past => Nat.not_le.mpr h (of_decide_eq_true past)
  let c := s.get' ⟨i⟩ live
  have step : scan s p i = if p c then scan s p (i + c.utf8Size) else i := by
    rw [scan,dif_neg live]; rfl
  if keep : p c then
    if ascii : c.val ≤ 127 then .next u (by rw [step,if_pos keep,Char.utf8Size,if_pos];exact ascii)
    else .stop (scan s p i) rfl
  else .stop i (by rw [step,if_neg keep])

@[specialize] private def scanBytes (s : String) (p : Char → Bool) (i : Nat) :=
  (byteScan s.utf8ByteSize _ (scalarStep s p) (fun j h _ =>
    ⟨j,by rw [scan,dif_pos (by simpa [String.atEnd] using h)]⟩) i ()).val

@[csimp] private theorem scan_eq : @scan = scanBytes := by
  funext s p i
  symm; exact (byteScan ..).property

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.extract 0 ⟨scan s (· != delimiter)⟩

private theorem any_from (s : String) (p : Char → Bool) (i : Nat) :
    String.anyAux s s.endPos p ⟨i⟩ = decide (scan s (fun c => !p c) i < s.utf8ByteSize) := by
  rw [String.anyAux,scan]
  by_cases h : i < s.utf8ByteSize
  · have live : (⟨i⟩ : String.Pos) < s.endPos := h
    have notEnd : ¬s.atEnd ⟨i⟩ := by simpa [String.atEnd] using h
    simp only [dif_pos live,dif_neg notEnd,String.get'_eq,String.next'_eq]
    by_cases found : p (s.get ⟨i⟩)
    · simp [found,h]
    · simpa [found] using any_from s p (s.next ⟨i⟩).byteIdx
  · have dead : ¬ (⟨i⟩ : String.Pos) < s.endPos := h
    have done : s.atEnd ⟨i⟩ := by simpa [String.atEnd] using h
    rw [dif_neg dead,dif_pos done]; simp [h]
termination_by s.utf8ByteSize-i
decreasing_by exact Nat.sub_lt_sub_left h (String.lt_next s ⟨i⟩)

/-- Share the byte traversal across delimiter checks. -/
private def containsScalar (s : String) (c : Char) : Bool :=
  scan s (· != c) < s.utf8ByteSize

@[csimp] private theorem contains_eq : @String.contains = containsScalar := by
  funext s c
  exact any_from s (· == c) 0

end Vive.Text
