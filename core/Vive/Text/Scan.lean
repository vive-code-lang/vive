-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Extract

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

/-- An early result, a single byte or a forward step across a multibyte scalar. -/
inductive ByteStep (read : Nat → σ → α) (i : Nat) (state : σ) where
  | next (s : σ) (h : read (i+1) s = read i state)
  | jump (j : UInt32) (lt : i < j.toNat) (s : σ) (h : read j.toNat s = read i state)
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
      | .jump pos later u eq =>
        let j := loop stop extent pos u
        ⟨j.val,j.property.trans eq⟩
      | .stop a eq => ⟨a,eq⟩
    else past _ (by simpa [UInt32.lt_iff_toNat_lt,extent] using h) s
  termination_by stop.toNat - i.toNat
  decreasing_by
    · rw [nextByte h]; exact Nat.sub_lt_sub_left (UInt32.lt_iff_toNat_lt.mp h) (Nat.lt_succ_self _)
    · exact Nat.sub_lt_sub_left (UInt32.lt_iff_toNat_lt.mp h) later

section
variable (s : String) (last : Nat) (bound : last ≤ s.utf8ByteSize)
    (stop : Nat → σ → UInt8 → Bool) (next : σ → UInt8 → σ) (done past : Nat → σ → α)

/-- Read bytes until the stopping test succeeds or the requested extent ends. -/
@[specialize] def walkBytes (i : Nat) (state : σ) : α :=
  if live : i < last then
    let b := s.getUtf8Byte i (Nat.lt_of_lt_of_le live bound)
    if stop i state b then done i state
    else walkBytes (i+1) (next state b)
  else past i state
termination_by last-i

@[inline] private def walkScan (start : Nat) (init : σ) :=
  (byteScan last (walkBytes s last bound stop next done past) (fun i live state => by
    have eq := walkBytes.eq_1 s last bound stop next done past i state
    rw [dif_pos live] at eq
    dsimp only at eq
    split at eq
    · exact .stop _ eq.symm
    · exact .next _ eq.symm)
    (fun i h state => ⟨past i state, by rw [walkBytes,dif_neg h]⟩) start init).val

@[csimp] private theorem walk_eq : @walkBytes = @walkScan := by
  funext σ α s last bound stop next done past i state
  symm; exact (byteScan ..).property

end

/-- A scalar may straddle the end of a substring. Keep the original
    read if its successor no longer fits in the cursor. -/
@[inline] private def ByteStep.nextChar {read : Nat → σ → α} {i : Nat} {a : σ}
    (c : Char) (b : σ) (eq : read (i+c.utf8Size) b = read i a) : ByteStep read i a :=
  if ascii : c.val ≤ 127 then
    .next b (by rwa [Char.utf8Size,if_pos] at eq; exact ascii)
  else
    let n := i + c.utf8Size
    let pos := UInt32.ofNat n
    if fits : pos.toNat = n then
      .jump pos (by rw [fits]; exact Nat.lt_add_of_pos_right c.utf8Size_pos)
        b (by rw [fits]; exact eq)
    else .stop (read n b) eq

/-- Pass the in-bounds character and its next offset to a checked step. -/
@[inline] private def readScalars (s : String) (last : Nat) (read : Nat → σ → α)
    (step : ∀ i, i < last → (c : Char) → s.get ⟨i⟩ = c → s.next ⟨i⟩ = ⟨i+c.utf8Size⟩ →
      ∀ a, ByteStep read i a)
    (past : ∀ i, ¬ i < last → ∀ a, {v // v = read i a}) (start : Nat) (init : σ) :
    {v // v = read start init} :=
  if valid : last ≤ s.utf8ByteSize then
    byteScan last read (fun i h a =>
      have live : ¬s.atEnd ⟨i⟩ := fun end_ => Nat.not_le.mpr (Nat.lt_of_lt_of_le h valid) (of_decide_eq_true end_)
      step i h (s.get' ⟨i⟩ live) rfl rfl a) past start init
  else ⟨read start init,rfl⟩

@[inline] private def foldRange (f : α → Char → α) (s : String) (last start : Nat) (a : α) :=
  readScalars s last (fun i => s.foldlAux f ⟨last⟩ ⟨i⟩) (fun i h c get next a =>
    ByteStep.nextChar c (f a c) (by
      symm
      rw [String.foldlAux,dif_pos (show (⟨i⟩ : String.Pos) < ⟨last⟩ from h)]
      dsimp only; rw [get,next]))
    (fun i h a => ⟨a,by
      dsimp only
      rw [String.foldlAux,dif_neg (show ¬(⟨i⟩ : String.Pos) < ⟨last⟩ from h)]⟩) start a

@[inline] private def anyRange (s : String) (last start : Nat) (p : Char → Bool) :=
  readScalars s last (fun i (_ : Unit) => s.anyAux ⟨last⟩ p ⟨i⟩) (fun i h c get next u => by
    have eq := String.anyAux.eq_1 s ⟨last⟩ p ⟨i⟩
    rw [dif_pos (show (⟨i⟩ : String.Pos) < ⟨last⟩ from h)] at eq
    dsimp only at eq; rw [get,next] at eq
    split at eq
    · exact .stop true eq.symm
    · exact ByteStep.nextChar c u eq.symm)
    (fun i h _ => ⟨false,by
      dsimp only
      rw [String.anyAux,dif_neg (show ¬(⟨i⟩ : String.Pos) < ⟨last⟩ from h)]⟩) start ()

@[specialize] private def scanBytes (s : String) (p : Char → Bool) (i : Nat) :=
  (readScalars s s.utf8ByteSize (fun n (_ : Unit) => scan s p n) (fun i h c get next u => by
    have eq := scan.eq_1 s p i
    rw [dif_neg (by simpa [String.atEnd] using h),String.get'_eq,String.next'_eq,get,next] at eq
    split at eq
    · exact ByteStep.nextChar c u eq.symm
    · exact .stop i eq.symm)
    (fun j h _ => ⟨j,by dsimp only; rw [scan,dif_pos (by simpa [String.atEnd] using h)]⟩) i ()).val

@[csimp] private theorem scan_eq : @scan = scanBytes := by
  funext s p i; symm; exact (readScalars ..).property

@[inline] private def foldString (f : α → Char → α) (init : α) (s : String) :=
  (foldRange f s s.utf8ByteSize 0 init).val

@[inline] private def foldSubstring (f : α → Char → α) (init : α) (s : Substring) :=
  (foldRange f s.str s.stopPos.byteIdx s.startPos.byteIdx init).val

@[csimp] private theorem foldString_eq : @String.foldl = @foldString := by
  funext α f init s; exact (foldRange ..).property.symm

@[csimp] private theorem foldSubstring_eq : @Substring.foldl = @foldSubstring := by
  funext α f init s; exact (foldRange ..).property.symm

@[inline] private def anyString (s : String) (p : Char → Bool) := (anyRange s s.utf8ByteSize 0 p).val
@[inline] private def anySubstring (s : Substring) (p : Char → Bool) :=
  (anyRange s.str s.stopPos.byteIdx s.startPos.byteIdx p).val

@[csimp] private theorem anyString_eq : @String.any = @anyString := by
  funext s p; exact (anyRange ..).property.symm

@[csimp] private theorem anySubstring_eq : @Substring.any = @anySubstring := by
  funext s p; exact (anyRange ..).property.symm

@[inline] private def allString (s : String) (p : Char → Bool) := !s.any (fun c => !p c)
@[inline] private def allSubstring (s : Substring) (p : Char → Bool) := !s.any (fun c => !p c)

@[csimp] private theorem allString_eq : @String.all = @allString := rfl

@[csimp] private theorem allSubstring_eq : @Substring.all = @allSubstring := rfl

/-- Share the delimiter loop across clients that search a complete string. -/
private def containsString (s : String) (c : Char) := s.any (· == c)
@[inline] private def containsSubstring (s : Substring) (c : Char) := s.any (· == c)

@[csimp] private theorem containsString_eq : @String.contains = @containsString := rfl

@[csimp] private theorem containsSubstring_eq : @Substring.contains = @containsSubstring := rfl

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

/-- Reuse the spelling when a delimiter or whitespace scan kept both boundaries. -/
@[inline] private def extract (s : String) (a b : String.Pos) :=
  if a = 0 ∧ b = s.endPos then s else s.extract a b

private theorem extract_eq : String.extract = extract := by
  funext s a b
  unfold extract
  split
  · rename_i h
    rw [h.1,h.2,extractAll]
  · rfl

private def trim (s : String) :=
  let part := s.toSubstring.trimLeft.trimRight
  extract s part.startPos part.stopPos

@[csimp] private theorem trim_eq : String.trim = trim := by
  funext s
  unfold trim
  rw [← extract_eq]
  rfl

@[inline] private def takePrefix (s : String) (p : Char → Bool) :=
  extract s 0 ⟨scan s p⟩

@[inline] private def dropPrefix (s : String) (p : Char → Bool) :=
  extract s ⟨scan s p⟩ s.endPos

@[csimp] private theorem takeWhile_eq : String.takeWhile = takePrefix := by
  funext s p; unfold takePrefix; rw [← extract_eq, ← endScan]; rfl

@[csimp] private theorem dropWhile_eq : String.dropWhile = dropPrefix := by
  funext s p; unfold dropPrefix; rw [← extract_eq, ← endScan]; rfl

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.takeWhile (· != delimiter)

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

/-- Count consecutive delimiters, retaining the first complete pair. -/
def hasPair (s : String) (mark : Char) :=
  s.foldl (fun n c => if n == 2 then n else if c == mark then n + 1 else 0) (0 : UInt8) == 2

end Vive.Text
