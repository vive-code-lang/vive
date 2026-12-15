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

private theorem readASCII (cs : List Char) (a i : Nat)
    (small : String.utf8ByteSize.go cs = cs.length) (live : i < String.utf8ByteSize.go cs) :
    String.utf8GetAux cs ⟨a⟩ ⟨a+i⟩ = Char.ofUInt8 ((String.mk cs).getUtf8Byte i live) := by
  induction cs generalizing a i with
  | nil => simp [String.utf8ByteSize.go] at live
  | cons c cs ih =>
    have size : c.utf8Size = 1 := (scalarWidths (c::cs) 0 0).2 small
    have limit : c.val ≤ 127 := by
      simp only [Char.utf8Size] at size
      split at size
      · assumption
      · split at size <;> (try split at size) <;> contradiction
    simp only [String.utf8ByteSize.go,List.length_cons,size] at small live
    change _ = Char.ofUInt8 (((c :: cs).flatMap String.utf8EncodeChar)[i]'_)
    simp only [List.flatMap_cons,String.utf8GetAux,String.utf8EncodeChar,if_pos limit,List.singleton_append]
    cases i with
    | zero =>
      simp only [Nat.add_zero,if_true,List.getElem_cons_zero]
      apply Char.ext
      apply UInt32.toNat_inj.mp
      have bound : c.val.toNat ≤ 127 := UInt32.le_iff_toNat_le.mp limit
      simp only [Char.ofUInt8, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
      omega
    | succ j =>
      simp only [String.Pos.mk.injEq,if_neg (show a ≠ a+(j+1) by omega),String.Pos.addChar_eq,size]
      rw [show a+(j+1) = a+1+j by omega]
      exact ih (a+1) j (by omega) (by omega)

/-- All bytes are scalars when UTF-8 and character counts agree. The
    caller chooses to stop or to advance with the checked successor. -/
@[inline] private def readScalars (s : String) (last : Nat) (read : Nat → σ → α)
    (step : ∀ i, i < last → (c : Char) → s.get ⟨i⟩ = c → s.next ⟨i⟩ = ⟨i+c.utf8Size⟩ →
      ∀ a, (∀ b, read (i+c.utf8Size) b = read i a → ByteStep read i a) → ByteStep read i a)
    (past : ∀ i, ¬ i < last → ∀ a, {v // v = read i a}) (start : Nat) (init : σ) :
    {v // v = read start init} :=
  if valid : last ≤ s.utf8ByteSize then
    if ascii : s.utf8ByteSize = s.length then
      byteScan last read (fun i h a =>
        have live := Nat.lt_of_lt_of_le h valid
        let c := inline Char.ofUInt8 (s.getUtf8Byte i live)
        have get : s.get ⟨i⟩ = c := by
          simpa only [Nat.zero_add] using readASCII s.data 0 i ascii live
        have one : c.utf8Size = 1 := by rw [←get]; exact (scalarWidths s.data 0 ⟨i⟩).2 ascii
        step i h c get (by rw [←get]; rfl) a (fun b eq => .next b (by rwa [one] at eq))) past start init
    else
      byteScan last read (fun i h a =>
        have live : ¬s.atEnd ⟨i⟩ := fun end_ => Nat.not_le.mpr (Nat.lt_of_lt_of_le h valid) (of_decide_eq_true end_)
        let c := s.get' ⟨i⟩ live
        step i h c rfl rfl a (ByteStep.nextChar c)) past start init
  else ⟨read start init,rfl⟩

@[inline] private def foldRange (f : α → Char → α) (s : String) (last start : Nat) (a : α) :=
  readScalars s last (fun i => s.foldlAux f ⟨last⟩ ⟨i⟩) (fun i h c get next a advance =>
    advance (f a c) (by
      dsimp only
      symm
      rw [String.foldlAux,dif_pos (show (⟨i⟩ : String.Pos) < ⟨last⟩ from h)]
      dsimp only; rw [get,next]))
    (fun i h a => ⟨a,by
      dsimp only
      rw [String.foldlAux,dif_neg (show ¬(⟨i⟩ : String.Pos) < ⟨last⟩ from h)]⟩) start a

@[inline] private def anyRange (s : String) (last start : Nat) (p : Char → Bool) :=
  readScalars s last (fun i (_ : Unit) => s.anyAux ⟨last⟩ p ⟨i⟩) (fun i h c get next u advance => by
    have eq := String.anyAux.eq_1 s ⟨last⟩ p ⟨i⟩
    rw [dif_pos (show (⟨i⟩ : String.Pos) < ⟨last⟩ from h)] at eq
    dsimp only at eq; rw [get,next] at eq
    split at eq
    · exact .stop true eq.symm
    · exact advance u eq.symm)
    (fun i h _ => ⟨false,by
      dsimp only
      rw [String.anyAux,dif_neg (show ¬(⟨i⟩ : String.Pos) < ⟨last⟩ from h)]⟩) start ()

/-- Stop at the first rejected scalar or the end of the window. -/
@[inline] private def scanBytes (s : String) (stop : String.Pos) (p : Char → Bool) (start : String.Pos) :=
  (readScalars s stop.byteIdx (fun n (_ : Unit) => Substring.takeWhileAux s stop p ⟨n⟩)
    (fun i h c get next u advance => by
      have eq := Substring.takeWhileAux.eq_1 s stop p ⟨i⟩
      simp only [dif_pos (show (⟨i⟩ : String.Pos) < stop from h),get,next] at eq
      split at eq
      · exact advance u eq.symm
      · exact .stop ⟨i⟩ eq.symm)
    (fun i h _ => ⟨⟨i⟩,by
      dsimp only
      rw [Substring.takeWhileAux,dif_neg (show ¬(⟨i⟩ : String.Pos) < stop from h)]⟩) start.byteIdx ()).val

@[csimp] private theorem scan_eq : Substring.takeWhileAux = scanBytes := by
  funext s stop p start
  symm; exact (readScalars ..).property

theorem skip_ge (s : String) (stop : String.Pos) (p : Char → Bool) (i : String.Pos) :
    i.byteIdx ≤ (Substring.takeWhileAux s stop p i).byteIdx := by
  fun_induction Substring.takeWhileAux s stop p i <;> rw [Substring.takeWhileAux.eq_1] <;>
    simp_all [-Nat.not_lt] <;> omega

/-- Byte offset at the end of the maximal prefix accepted by `p`. -/
@[inline] def scan (s : String) (p : Char → Bool) (i : Nat := 0) :=
  (Substring.takeWhileAux s s.endPos p ⟨i⟩).byteIdx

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

/-- Keep the original window when no trimming is needed. -/
@[inline] private def trimFront (s : Substring) :=
  if (s.str.get s.startPos).isWhitespace then
    {s with startPos := Substring.takeWhileAux s.str s.stopPos Char.isWhitespace s.startPos}
  else s

@[csimp] private theorem trimLeft_eq : Substring.trimLeft = trimFront := by
  funext ⟨s,start,stop⟩
  by_cases white : (s.get start).isWhitespace <;>
    simp [trimFront,white,Substring.trimLeft,Substring.dropWhile]
  rw [Substring.takeWhileAux]; split <;> simp [white]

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

/-- Remember the last cut and the preceding fields in reverse order. -/
@[inline] private def readFields (s : String) (p : Char → Bool) :=
  readScalars s s.utf8ByteSize (fun i (a : Nat × List String) => s.splitAux p ⟨a.1⟩ ⟨i⟩ a.2)
    (fun i h c get next a advance => by
      have eq := String.splitAux.eq_1 s p ⟨a.1⟩ ⟨i⟩ a.2
      have live : ¬s.atEnd ⟨i⟩ := fun end_ => Nat.not_le.mpr h (of_decide_eq_true end_)
      simp only [dif_neg live,get,next] at eq
      split at eq
      · exact advance (i+c.utf8Size,s.extract ⟨a.1⟩ ⟨i⟩ :: a.2) eq.symm
      · exact advance a eq.symm)
    (fun i h a => ⟨(extract s ⟨a.1⟩ ⟨i⟩ :: a.2).reverse,by
      dsimp only
      rw [String.splitAux.eq_1,dif_pos (show s.atEnd ⟨i⟩ from decide_eq_true (Nat.le_of_not_gt h)),extract_eq]⟩) 0 (0,[])

@[inline] private def splitString (s : String) (p : Char → Bool) := (readFields s p).val

@[csimp] private theorem splitString_eq : String.split = splitString := by
  funext s p
  exact (readFields s p).property.symm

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
  funext s p; unfold takePrefix; rw [← extract_eq]; rfl

@[csimp] private theorem dropWhile_eq : String.dropWhile = dropPrefix := by
  funext s p; unfold dropPrefix; rw [← extract_eq]; rfl

/-- Split at the first delimiter without interpreting the suffix. -/
@[inline] def splitFirst? (s : String) (sep : Char) : Option (String × String) :=
  let i := scan s (· != sep)
  if i == s.utf8ByteSize then none
  else some (s.extract 0 ⟨i⟩,s.extract ⟨i+sep.utf8Size⟩ s.endPos)

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.takeWhile (· != delimiter)

/-- Read a field and its optional suffix. Only header projections may
    ignore additional fields. -/
@[inline] def splitField? (s : String) (sep : Char) (complete := true) : Option (String × Option String) :=
  match splitFirst? s sep with
  | none => some (s,none)
  | some (name,rest) =>
    if complete && rest.contains sep then none
    else some (name,some (if complete then rest else before rest sep))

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
    have width : c.utf8Size = 1 := (scalarWidths (c::cs) 0 0).2 ascii
    simp only [String.utf8ByteSize.go,List.length_cons,width] at ascii bound
    simp only [String.utf8PrevAux,String.Pos.addChar_eq,width,String.Pos.mk.injEq]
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

/-- Compile the String wrappers with the same checked positions as Substring. -/
@[inline] private def sliceString (part : Substring → Nat → Substring) (s : String) (n : Nat) :=
  (part s.toSubstring n).toString

private abbrev takeString := sliceString Substring.take
private abbrev dropString := sliceString Substring.drop
private abbrev takeRightString := sliceString Substring.takeRight
private abbrev dropRightString := sliceString Substring.dropRight

@[csimp] private theorem takeString_eq : String.take = takeString := rfl
@[csimp] private theorem dropString_eq : String.drop = dropString := rfl
@[csimp] private theorem takeRightString_eq : String.takeRight = takeRightString := rfl
@[csimp] private theorem dropRightString_eq : String.dropRight = dropRightString := rfl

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

/-- Byte offset of the first consecutive pair, or the end if none. -/
def findPair (s : String) (mark : Char) (start := 0) : Nat :=
  let i := scan s (· != mark) start
  let j := i + mark.utf8Size
  if j < s.utf8ByteSize then
    if s.get ⟨j⟩ == mark then i else findPair s mark j
  else s.utf8ByteSize
termination_by s.utf8ByteSize - start
decreasing_by
  have : start ≤ i := skip_ge s s.endPos _ ⟨start⟩
  have := mark.utf8Size_pos
  omega

@[inline] def hasPair (s : String) (mark : Char) :=
  findPair s mark != s.utf8ByteSize

end Vive.Text
