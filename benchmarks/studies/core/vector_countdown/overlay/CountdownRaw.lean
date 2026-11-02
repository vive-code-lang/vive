import Vive.Values.RangeReference
import Vive.Values.ReferenceHistory

namespace Vive.Values.Countdown
open Reference
variable {slots before after : Slots}

def length (slots : Slots) (i : Nat) : Nat :=
  ((readLength slots {} i).toOption).getD 0

def bufferRead (slots : Slots) (i : Nat) : Result (Nat × Array Value) := do
  match ← liveAt slots i with
  | .buffer cap cells | .reference (.buffer cap cells) => pure (cap,cells)
  | _ => throw "reference: expected buffer"

theorem length_seen (read : readLength slots mem i = .ok n) : length slots i = n := by
  have same : readLength slots {} i = readLength slots mem i := rfl
  simp [length,same,read,Except.toOption]

theorem buffer_length (read : bufferRead slots i = .ok (cap,cells)) : length slots i = cells.size := by
  cases found : liveAt slots i with
  | error => simp [bufferRead,found,bind,Except.bind] at read
  | ok value =>
    cases value <;> simp [bufferRead,found,bind,Except.bind,pure,Except.pure] at read
    case buffer capacity values =>
      obtain ⟨rfl,rfl⟩ := read
      simp [length,readLength,found,bind,Except.bind,pure,Except.pure,Except.toOption]
    case reference target =>
      cases target <;> simp [bufferRead,found,bind,Except.bind,pure,Except.pure] at read
      obtain ⟨rfl,rfl⟩ := read
      simp [length,readLength,found,bind,Except.bind,pure,Except.pure,Except.toOption]

theorem buffer_in_frame (read : bufferRead slots i = .ok (cap,cells)) : i < slots.size := by
  by_cases inside : i < slots.size
  · exact inside
  · simp [bufferRead,liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt inside),bind,Except.bind] at read

theorem length_eq (same : after[i]? = before[i]?) : length after i = length before i := by
  simp [length,readLength,liveAt,same]

theorem word_eq (same : after[i]? = before[i]?) : Range.word after i = Range.word before i := by
  simp [Range.word,readArg,liveAt,same]

theorem length_set_other (different : dst ≠ i) (value : Option Value) :
    length (slots.set! dst value) i = length slots i := by
  apply length_eq
  exact Range.set_other dst value i (by simpa using Ne.symm different)

theorem buffer_set_length (inside : i < slots.size) (cells : Array Value) (cap : Nat) :
    length (slots.set! i (some (.buffer cap cells))) i = cells.size := by
  simp [length,readLength,liveAt,Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_self_of_lt inside,bind,Except.bind,pure,Except.pure,Except.toOption]

private theorem pair_other (a b : Nat) (x y : Option Value) :
    ∀ i, i ∉ [a,b] → ((slots.set! a x).set! b y)[i]? = slots[i]? := by
  intro i outside
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at outside
  rw [Range.set_other b y i (by simpa using outside.2),
    Range.set_other a x i (by simpa using outside.1)]

/-- Measurement transports through UInt64 modulo. It never claims that an
    arbitrary source length fits a machine word. Missing output slots project
    to zero; the eventual access still requires its actual raw read witness. -/
theorem measured (different : dst ≠ source)
    (raw : runOp policy slots mem (.len dst source) = .ok out) :
    Range.word out.slots dst ≤ length out.slots source := by
  obtain ⟨n,read,done⟩ := bind_ok raw
  cases done
  rw [length_set_other different, length_seen read]
  exact Nat.le_trans (Range.set_word_le dst n.toUInt64) (Nat.mod_le ..)

/-- A successful take removes exactly one initialized element. Ordinary
    refusal leaves the original length and every caller slot unchanged. -/
theorem take_shape (different : buf ≠ elem)
    (raw : runOp policy slots mem (.take buf elem) = .ok out) :
    (if out.ok then length out.slots buf + 1 = length slots buf
      else out.slots = slots) ∧
    (∀ i, i ∉ [buf,elem] → out.slots[i]? = slots[i]?) := by
  obtain ⟨⟨cap,cells⟩,read,tail⟩ := bind_ok raw
  change bufferRead slots buf = .ok (cap,cells) at read
  have inside := buffer_in_frame read
  cases last : cells.back? with
  | none =>
    simp [last,pure,Except.pure] at tail
    cases tail
    exact ⟨rfl,fun _ _ => rfl⟩
  | some item =>
    simp [last,pure,Except.pure] at tail
    cases tail
    refine ⟨?_,pair_other buf elem _ _⟩
    change length ((slots.set! buf (some (.buffer cap cells.pop))).set! elem (some item)) buf + 1 = length slots buf
    rw [length_set_other (Ne.symm different),buffer_set_length inside,buffer_length read]
    have nonempty : cells.size ≠ 0 := by
      intro zero
      have empty : cells = #[] := Array.size_eq_zero_iff.mp zero
      simp [empty] at last
    simp only [Array.size_pop]
    omega

/-- Both exchange outcomes preserve length. Even on success only the buffer
    and the independent caller item can change; the measured word and index
    remain available when those slots are distinct. -/
theorem exchange_shape (different : buf ≠ elem)
    (raw : runOp policy slots mem (.exchange buf index elem) = .ok out) :
    length out.slots buf = length slots buf ∧
    (∀ i, i ∉ [buf,elem] → out.slots[i]? = slots[i]?) := by
  obtain ⟨⟨cap,cells⟩,read,next⟩ := bind_ok raw
  change bufferRead slots buf = .ok (cap,cells) at read
  have inside := buffer_in_frame read
  obtain ⟨i,_,next⟩ := bind_ok next
  obtain ⟨item,_,done⟩ := bind_ok next
  by_cases bound : i.toNat < cells.size
  · simp [IndexedBuffer.exchange,bound,pure,Except.pure] at done
    cases done
    refine ⟨?_,pair_other buf elem _ _⟩
    change length ((slots.set! buf (some (.buffer cap (cells.set i.toNat item)))).set! elem (some cells[i.toNat])) buf = length slots buf
    rw [length_set_other (Ne.symm different),buffer_set_length inside,buffer_length read]
    simp
  · simp [IndexedBuffer.exchange,bound,pure,Except.pure] at done
    cases done
    exact ⟨rfl,fun _ _ => rfl⟩

/-- The exact unsigned operation supplies the predecessor bound only under
    a proved positive source. Zero minus one remains UInt64.max. -/
theorem predecessor (positive : 0 < Range.word slots source)
    (raw : runOp policy slots mem (.bin .sub dst (.reg source) (.lit 1)) = .ok out) :
    Range.word out.slots dst ≤ Range.word slots source - 1 := by
  obtain ⟨left,read,next⟩ := bind_ok raw
  obtain ⟨right,literal,done⟩ := bind_ok next
  simp [readArg,pure,Except.pure] at literal
  subst right
  cases done
  have seen : Range.word slots source = left.toNat := by simp [Range.word,read,Except.toOption]
  have ordered : (1 : UInt64) ≤ left := by
    apply UInt64.le_iff_toNat_le.mpr
    simp only [UInt64.toNat_ofNat]
    omega
  calc
    Range.word _ dst ≤ (left - (1 : UInt64)).toNat := Range.set_word_le dst _
    _ = Range.word slots source - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ ordered]
      simpa using congrArg (fun n => n-1) seen.symm

theorem comparison_positive
    (raw : runOp policy slots mem (.cmp .lt left (.reg target)) = .ok out)
    (success : out.ok = true) : 0 < Range.word slots target := by
  obtain ⟨a,_,next⟩ := bind_ok raw
  obtain ⟨b,read,done⟩ := bind_ok next
  cases done
  have ordered : a.toNat < b.toNat := by
    simpa [Cmp.eval,UInt64.lt_iff_toNat_lt] using success
  have seen : Range.word slots target = b.toNat := by simp [Range.word,read,Except.toOption]
  omega

/-- Actual interpreter histories provide the provenance for the shared raw
    CFG relation, including calls and refused window preflights. -/
theorem raw_history (path : History p policy proc start pc slots) :
    Optimize.Visit (Range.RawStep proc policy) start pc slots := by
  induction path with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior (.jump atPC)
  | op _ atPC raw prior => exact .next prior (.op atPC raw)
  | windowRefused _ atPC _ prior => exact .next prior (.windowRefused atPC)
  | call _ atPC _ _ _ _ prior _ => exact .next prior (.call atPC _ _)

/-- An explicit witness to the zero-underflow case that the analysis must not
    admit merely because mathematical truncated subtraction would yield zero. -/
theorem zero_predecessor_wraps : ((0 : UInt64) - 1).toNat = 18446744073709551615 := by decide

end Vive.Values.Countdown
