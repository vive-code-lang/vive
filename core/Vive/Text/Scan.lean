-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Text

/-- Read one scalar at a UTF-8 boundary. -/
@[inline] def scalarAt (s : String) (i : Nat) : Char :=
  if h : s.atEnd ⟨i⟩ then s.get ⟨i⟩ else s.get' ⟨i⟩ h

/-- Reuse the in-bounds scalar reader even when the source asks for a first character. -/
@[inline] private def readChar (s : String) (p : String.Pos) := scalarAt s p.byteIdx
@[inline] private def firstChar (s : String) := scalarAt s 0
@[inline] private def headChar (s : Substring) := scalarAt s.str s.startPos.byteIdx

@[csimp] private theorem read_eq : String.get = readChar := by
  funext s p
  unfold readChar scalarAt
  split <;> rfl

@[csimp] private theorem first_eq : String.front = firstChar := by
  funext s; exact congrFun (congrFun read_eq s) 0

@[csimp] private theorem head_eq : Substring.front = headChar := by
  funext s; exact congrFun (congrFun read_eq s.str) s.startPos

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

/-- The byte loop handles an ASCII prefix. Every remaining scalar and
    out-of-range substring uses the original fold at the current cursor. -/
@[inline] private def foldRange (f : α → Char → α) (s : String) (last start : Nat) (a : α) :
    {v // v = s.foldlAux f ⟨last⟩ ⟨start⟩ a} :=
  let read (i : Nat) := s.foldlAux f ⟨last⟩ ⟨i⟩
  if valid : last ≤ s.utf8ByteSize then
    byteScan last read (fun i h a =>
      have live : ¬ s.atEnd ⟨i⟩ := fun past => Nat.not_le.mpr (Nat.lt_of_lt_of_le h valid) (of_decide_eq_true past)
      let c := s.get' ⟨i⟩ live
      if ascii : c.val ≤ 127 then .next (f a c) (by
        symm; dsimp only [read]
        rw [String.foldlAux,dif_pos (show (⟨i⟩ : String.Pos) < ⟨last⟩ from h)]
        change read (i+c.utf8Size) (f a c) = _
        rw [Char.utf8Size,if_pos]; exact ascii)
      else .stop (read i a) rfl)
      (fun i h a => ⟨a,by
        dsimp only [read]
        rw [String.foldlAux,dif_neg (show ¬(⟨i⟩ : String.Pos) < ⟨last⟩ from h)]⟩) start a
  else ⟨read start a,rfl⟩

@[inline] private def foldString (f : α → Char → α) (init : α) (s : String) :=
  (foldRange f s s.utf8ByteSize 0 init).val

@[inline] private def foldSubstring (f : α → Char → α) (init : α) (s : Substring) :=
  (foldRange f s.str s.stopPos.byteIdx s.startPos.byteIdx init).val

@[csimp] private theorem foldString_eq : @String.foldl = @foldString := by
  funext α f init s; exact (foldRange ..).property.symm

@[csimp] private theorem foldSubstring_eq : @Substring.foldl = @foldSubstring := by
  funext α f init s; exact (foldRange ..).property.symm

/-- On a complete suffix, the shared scalar scan gives the same byte cursor. -/
private theorem endScan (s : String) (p : Char → Bool) (i : Nat) :
    Substring.takeWhileAux s s.endPos p ⟨i⟩ = ⟨scan s p i⟩ := by
  rw [Substring.takeWhileAux,scan]
  by_cases h : (⟨i⟩ : String.Pos) < s.endPos
  · have live : ¬ s.atEnd ⟨i⟩ := fun past => Nat.not_le.mpr h (of_decide_eq_true past)
    rw [dif_pos h,dif_neg live,show s.get' ⟨i⟩ live = s.get ⟨i⟩ from rfl]
    split
    · exact endScan s p (s.next ⟨i⟩).byteIdx
    · rfl
  · rw [dif_neg h,dif_pos (show s.atEnd ⟨i⟩ from decide_eq_true (Nat.le_of_not_gt h))]
termination_by s.utf8ByteSize-i
decreasing_by exact Nat.sub_lt_sub_left h (String.lt_next s ⟨i⟩)

/-- Keep the original window if there are no spaces. A shortened window
    must stop at its own end. -/
@[inline] private def trimFront (s : Substring) :=
  if !(scalarAt s.str s.startPos.byteIdx).isWhitespace then s else
  if s.stopPos == s.str.endPos then
    {s with startPos := ⟨scan s.str Char.isWhitespace s.startPos.byteIdx⟩}
  else s.trimLeft

@[csimp] private theorem trimLeft_eq : Substring.trimLeft = trimFront := by
  funext ⟨s,start,stop⟩
  have eq : scalarAt s start.byteIdx = s.get start := (congrFun (congrFun read_eq s) start).symm
  by_cases white : (s.get start).isWhitespace
  · by_cases h : stop = s.endPos
    · simp [trimFront,eq,white,h,Substring.trimLeft,Substring.dropWhile,← endScan]
    · simp [trimFront,eq,white,h]
  · simp [trimFront,eq,white,Substring.trimLeft,Substring.dropWhile]
    rw [Substring.takeWhileAux];split <;> simp [white]

@[inline] private def takePrefix (s : String) (p : Char → Bool) :=
  s.extract 0 ⟨scan s p⟩

@[inline] private def dropPrefix (s : String) (p : Char → Bool) :=
  s.extract ⟨scan s p⟩ s.endPos

@[csimp] private theorem takeWhile_eq : String.takeWhile = takePrefix := by
  funext s p; unfold takePrefix; rw [← endScan]; rfl

@[csimp] private theorem dropWhile_eq : String.dropWhile = dropPrefix := by
  funext s p; unfold dropPrefix; rw [← endScan]; rfl

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.takeWhile (· != delimiter)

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

/-- When byte and scalar counts agree, every scalar occupies one byte. -/
private theorem scalarWidths (cs : List Char) (a i : String.Pos) :
    cs.length ≤ String.utf8ByteSize.go cs ∧
    (String.utf8ByteSize.go cs = cs.length → (String.utf8GetAux cs a i).utf8Size = 1) := by
  induction cs generalizing a with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons c cs ih =>
    have ⟨count, rest⟩ := ih (a+c)
    have := c.utf8Size_pos
    simp only [String.utf8ByteSize.go,List.length_cons,String.utf8GetAux]
    refine ⟨by omega, fun h => ?_⟩
    split
    · omega
    · exact rest (by omega)

private theorem asciiAdvance (s : String) (b e p n : Nat) (fits : b+p ≤ e) (ascii : s.utf8ByteSize = s.length) :
    b + ((Substring.mk s ⟨b⟩ ⟨e⟩).nextn n ⟨p⟩).byteIdx = min (b+p+n) e := by
  induction n generalizing p with
  | zero => simp [Substring.nextn,Nat.min_eq_left fits]
  | succ n ih =>
    simp only [Substring.nextn,Substring.next,String.Pos.add_eq,String.Pos.mk.injEq,
      String.next,String.Pos.addChar_byteIdx,String.get,(scalarWidths s.data 0 ⟨b+p⟩).2 ascii]
    split <;> rw [ih _ (by omega)] <;> omega

/-- Clip a scalar offset directly on ASCII input. Keep the UTF-8 walk otherwise. -/
@[inline] private def slicePos (s : String) (b e : String.Pos) (n : Nat) : String.Pos :=
  if s.utf8ByteSize = s.length ∧ b.byteIdx ≤ e.byteIdx then
    ⟨min (b.byteIdx+n) e.byteIdx⟩
  else b + (Substring.mk s b e).nextn n 0

private theorem slicePos_eq (ss : Substring) (n : Nat) :
    ss.startPos + ss.nextn n 0 = slicePos ss.str ss.startPos ss.stopPos n := by
  unfold slicePos
  split
  · rename_i h
    obtain ⟨s,⟨b⟩,⟨e⟩⟩ := ss
    exact String.Pos.ext (asciiAdvance s b e 0 n h.2 h.1)
  · rfl

@[inline] private def dropScalars (ss : Substring) (n : Nat) :=
  {ss with startPos := slicePos ss.str ss.startPos ss.stopPos n}

@[inline] private def takeScalars (ss : Substring) (n : Nat) :=
  {ss with stopPos := slicePos ss.str ss.startPos ss.stopPos n}

@[csimp] private theorem drop_eq : Substring.drop = dropScalars := by
  funext ss n
  unfold dropScalars
  rw [←slicePos_eq]; rfl

@[csimp] private theorem take_eq : Substring.take = takeScalars := by
  funext ss n
  unfold takeScalars
  rw [←slicePos_eq]; rfl

private theorem asciiPrev (cs : List Char) (a p : Nat) (ascii : String.utf8ByteSize.go cs = cs.length)
    (h : a < p) (bound : p ≤ a+cs.length) :
    String.utf8PrevAux cs ⟨a⟩ ⟨p⟩ = ⟨p-1⟩ := by
  induction cs generalizing a with
  | nil => simp at bound; omega
  | cons c cs ih =>
    have := (scalarWidths cs 0 0).1
    have := c.utf8Size_pos
    simp only [String.utf8ByteSize.go,List.length_cons] at ascii bound
    simp only [String.utf8PrevAux,String.Pos.addChar_eq,show c.utf8Size = 1 by omega,String.Pos.mk.injEq]
    split
    · exact String.Pos.ext (by dsimp; omega)
    · exact ih _ (by omega) (by omega) (by omega)

private theorem asciiRetreat (s : String) (b e p n : Nat)
    (fits : p ≤ s.length - b) (ascii : s.utf8ByteSize = s.length) :
    (Substring.mk s ⟨b⟩ ⟨e⟩).prevn n ⟨p⟩ = ⟨p-n⟩ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have step : (Substring.mk s ⟨b⟩ ⟨e⟩).prev ⟨p⟩ = ⟨p-1⟩ := by
      simp only [Substring.prev,String.Pos.add_eq,String.Pos.mk.injEq]
      split
      · simp [show p = 0 by omega]
      · have prev : s.prev ⟨b+p⟩ = ⟨b+p-1⟩ := by
          rw [String.prev, if_neg (show (⟨b+p⟩ : String.Pos) ≠ 0 by simp [←String.Pos.mk_zero]; omega)]
          exact asciiPrev s.data 0 _ ascii (by omega) (by change b+p ≤ 0+s.length; omega)
        rw [prev]
        exact String.Pos.ext (by dsimp; omega)
    rw [Substring.prevn,step,ih _ (by omega)]
    exact String.Pos.ext (by dsimp; omega)

/-- Clip the scalar offset from the end on ASCII input. -/
@[inline] private def rightPos (s : String) (b e : String.Pos) (n : Nat) :=
  if s.utf8ByteSize = s.length ∧ e.byteIdx ≤ s.length then
    ⟨max b.byteIdx (e.byteIdx-n)⟩
  else b + (Substring.mk s b e).prevn n ⟨e.byteIdx-b.byteIdx⟩

private theorem rightPos_eq (ss : Substring) (n : Nat) :
    ss.startPos + ss.prevn n ⟨ss.bsize⟩ = rightPos ss.str ss.startPos ss.stopPos n := by
  obtain ⟨s,⟨b⟩,⟨e⟩⟩ := ss
  unfold rightPos
  split
  · rename_i h
    simp only [Substring.bsize]
    rw [asciiRetreat s b e (Nat.sub e b) n (Nat.sub_le_sub_right h.2 b) h.1]
    exact String.Pos.ext (by dsimp; omega)
  · rfl

@[inline] private def takeLast (ss : Substring) (n : Nat) :=
  {ss with startPos := rightPos ss.str ss.startPos ss.stopPos n}

@[inline] private def dropLast (ss : Substring) (n : Nat) :=
  {ss with stopPos := rightPos ss.str ss.startPos ss.stopPos n}

@[csimp] private theorem takeRight_eq : Substring.takeRight = takeLast := by
  funext ss n; unfold takeLast; rw [← rightPos_eq];rfl

@[csimp] private theorem dropRight_eq : Substring.dropRight = dropLast := by
  funext ss n; unfold dropLast; rw [← rightPos_eq];rfl

/-- Compare a prefix or suffix with the two byte windows visible to the compiler. -/
@[inline] private def matchPart (ss : Substring) (term : String) : Bool :=
  inline (ss.beq term.toSubstring)

private def hasPrefix (s pre : String) :=
  matchPart (s.toSubstring.take pre.length) pre

@[csimp] private theorem startsWith_eq : String.startsWith = hasPrefix := rfl

private def hasSuffix (s post : String) :=
  if s.utf8ByteSize < post.utf8ByteSize then false
  else matchPart (s.toSubstring.takeRight post.length) post

@[csimp] private theorem endsWith_eq : String.endsWith = hasSuffix := by
  funext s post
  change matchPart (s.toSubstring.takeRight post.length) post = _
  unfold hasSuffix
  split
  · have short : (s.toSubstring.takeRight post.length).bsize ≠ post.utf8ByteSize := by
      change s.utf8ByteSize - (s.toSubstring.takeRight post.length).startPos.byteIdx ≠ post.utf8ByteSize
      omega
    change (_ == post.utf8ByteSize && _) = false
    rw [beq_eq_false_iff_ne.mpr short,Bool.false_and]
  · rfl

end Vive.Text
