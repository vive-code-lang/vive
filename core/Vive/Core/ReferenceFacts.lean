import Vive.Core.Reference.Operands
import Vive.Memory.Check

namespace Vive.Core.Reference

theorem CallInventory.value_eq_join (s : Slots) (i : Nat) : s[i]! = s[i]?.join := by
  rw [getElem!_def]
  cases s[i]? <;> rfl

/-- Equal frame entries have equal live values, including empty or absent slots. -/
theorem Slots.read_congr {s t : Slots} {i j : Nat} (same : s[i]? = t[j]?) : s[i]! = t[j]! := by
  simp only [CallInventory.value_eq_join,same]

/-- Writing within the frame replaces one value. An absent slot still reads empty. -/
theorem Slots.read_set {s : Slots} {i j : Nat} {v : Option Value} :
    (s.set! i v)[j]! = if i = j then if i < s.size then v else none else s[j]! := by
  rw [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split <;> simp_all [CallInventory.value_eq_join]
  split <;> rfl

theorem Slots.set_other {s : Slots} {i j : Nat} {v : Option Value} (apart : i ≠ j) :
    (s.set! i v)[j]! = s[j]! := by rw [read_set,if_neg apart]

theorem Slots.set_here {s : Slots} {v : Option Value} (room : i < s.size) :
    (s.set! i v)[i]! = v := by rw [read_set,if_pos rfl,if_pos room]

/-- A successful read of the updated position recovers the written value. -/
theorem Slots.written {s : Slots} {i : Nat} {a : Option Value}
    (hit : (s.set! i a)[i]! = some v) : a = some v := by
  rw [read_set,if_pos rfl] at hit
  split at hit <;> first | exact hit | contradiction

theorem Slots.present {s : Slots} {i : Nat} : s[i]! = some v ↔ s[i]? = some (some v) := by
  rw [CallInventory.value_eq_join]
  cases s[i]? <;> simp

/-- A successful operand read identifies the live value in its slot. -/
theorem liveAt_iff {s : Slots} : liveAt s i = .ok v ↔ s[i]! = some v := by
  rw [CallInventory.value_eq_join]
  unfold liveAt
  cases s[i]?.join <;> simp [throw]

theorem readByteView_iff {s : Slots} : readByteView s i = .ok v ↔ s[i]! = some (.byteView v) := by
  rw [← liveAt_iff]
  unfold readByteView
  cases liveAt s i with
  | error _ => simp [bind,Except.bind]
  | ok x => cases x <;> simp [bind,Except.bind,pure,Except.pure]

def ByteView.span (v : ByteView) : Vive.Memory.Span ByteRegion := ⟨v.region,v.start,v.length⟩

/-- Absolute offsets count bytes. A typed descriptor's length counts
    objects, so its footprint uses the represented width. -/
def ByteView.extent (v : ByteView) (width : Nat) :=
  {v with length := if width = 1 then v.length else v.length * width}

@[simp] theorem ByteView.extent_one (v : ByteView) : v.extent 1 = v := rfl

theorem ByteView.extent_eq (v : ByteView) (n : Nat) : v.extent n = {v with length := v.length * n} := by
  unfold extent; split <;> simp_all

@[simp] theorem ByteView.extent_length (v : ByteView) (n : Nat) : (v.extent n).length = v.length * n := by
  rw [extent_eq]

namespace ByteOrigin

/-- The child names the same region and stays inside the parent's endpoints. -/
structure Within (parent child : ByteView) : Prop where
  region : child.region = parent.region
  lower : parent.start ≤ child.start
  upper : child.start+child.length ≤ parent.start+parent.length

theorem Within.refl (v : ByteView) : Within v v := ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
theorem Within.then (parent : Within u v) (child : Within v w) : Within u w :=
  ⟨child.region.trans parent.region,Nat.le_trans parent.lower child.lower,Nat.le_trans child.upper parent.upper⟩

theorem Within.spans (h : Within parent child) : child.span.within parent.span :=
  ⟨h.region,h.lower,h.upper⟩

theorem Within.scale (h : Within v w) (pos : 0 < a) (bound : b ≤ a) :
    Within (v.extent a) (w.extent b) := by
  refine ⟨h.region, h.lower, ?_⟩
  have lower := h.lower
  have upper := h.upper
  simp only [ByteView.extent_eq]
  have limit := Nat.mul_le_mul_left w.length bound
  cases a with
  | zero => contradiction
  | succ n =>
    have scaled := Nat.mul_le_mul_right n (show w.length ≤ v.length by omega)
    simp only [Nat.mul_succ] at limit ⊢
    omega

/-- A projection can leave the frame unchanged or publish a descriptor
    inside the source's physical byte range. -/
def Narrowed (s t : Slots) (src dst parentSize childSize : Nat) :=
  t = s ∨ ∃ p v, readByteView s src = .ok p ∧ t = s.set! dst (some (.byteView v)) ∧
    Within (p.extent parentSize) (v.extent childSize)

end ByteOrigin

theorem ByteView.extent_mono (v : ByteView) (h : a ≤ b) : ByteOrigin.Within (v.extent b) (v.extent a) := by
  refine ⟨rfl,Nat.le_refl _,?_⟩
  simp only [extent_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem ByteView.window_within {parent child : ByteView} {start count : Nat}
    (selected : parent.window start count = some child) : ByteOrigin.Within parent child := by
  unfold ByteView.window at selected
  split at selected
  · contradiction
  cases selected
  refine ⟨rfl,?_,?_⟩ <;> by_cases empty : count = 0 <;> simp [empty] <;> omega

theorem readArg_reg_congr (same : t[i]? = s[i]?) : readArg t (.reg i) = readArg s (.reg i) := by
  simp only [readArg,liveAt,same]

theorem readArg_set_word_other (a : Arg) (away : a ≠ .reg i) (s : Slots) (x : UInt64) :
    readArg (s.set! i (some (.word x))) a = readArg s a := by
  cases a with
  | lit => rfl
  | reg j =>
    have ne : i ≠ j := fun same => away (by rw [same])
    simp [readArg,liveAt,Array.set!_eq_setIfInBounds,ne]

/-- A register operand reads exactly the live word in its physical slot. -/
theorem readArg_reg_iff {s : Slots} : readArg s (.reg i) = .ok w ↔ s[i]? = some (some (.word w)) := by
  simp only [readArg, liveAt]
  cases s[i]? with
  | none => simp [bind, Except.bind]
  | some slot =>
    cases slot with
    | none => simp [bind, Except.bind]
    | some value => cases value <;> simp [bind, Except.bind, pure, Except.pure]

theorem readArg_word_iff {s : Slots} : readArg s (.reg i) = .ok w ↔ s[i]! = some (.word w) :=
  readArg_reg_iff.trans Slots.present.symm

theorem readArg_reg_inside (read : readArg s (.reg i) = .ok w) : i < s.size :=
  (Array.getElem?_eq_some_iff.mp (readArg_reg_iff.mp read)).1

theorem readArg_set_word_self {s : Slots} (inside : i < s.size) (w : UInt64) :
    readArg (s.set! i (some (.word w))) (.reg i) = .ok w := by
  exact readArg_word_iff.mpr (Slots.set_here inside)

theorem readArg_written {s : Slots}
    (read : readArg (s.set! d (some (.word v))) (.reg d) = .ok w) : w = v :=
  Value.word.inj (Option.some.inj (Slots.written (readArg_word_iff.mp read))).symm

theorem liveAt_set_self {s : Slots} (bound : i < s.size) (v : Value) : liveAt (s.set! i (some v)) i = .ok v := by
  exact liveAt_iff.mpr (Slots.set_here bound)

theorem liveAt_set_other {s : Slots} (away : d ≠ i) : liveAt (s.set! d v) i = liveAt s i := by
  simp [liveAt, Array.set!_eq_setIfInBounds, away]

/-- A length query observes only the result of reading the named slot. -/
theorem readLength_congr (same : liveAt s i = liveAt t j) : readLength s i = readLength t j := by
  unfold readLength
  rw [same]

theorem readLength_frame {s t : Slots} (same : s[i]? = t[i]?) : readLength s i = readLength t i :=
  readLength_congr (by unfold liveAt; rw [same])

theorem readLength_of_slice (view : liveAt s i = .ok (.slice cells first stop)) :
    readLength s i = .ok (stop - first) := by
  unfold readLength
  rw [view]
  rfl

/-- Reading a word storage slot and asking for its length observe the same
    subarray, including a borrowed owner and a span with a nonzero start. -/
theorem readLength_of_readWords (h : readWords s i = .ok xs) : readLength s i = .ok xs.size := by
  obtain ⟨v,live,words⟩ := Result.bind_ok h
  unfold readLength
  rw [live]
  cases v <;> try contradiction
  case' reference v => cases v <;> try contradiction
  all_goals cases words; dsimp only [bind,Except.bind,pure,Except.pure] <;> simp [Array.toSubarray,Subarray.size]

end Vive.Core.Reference

namespace Vive.Core.OwnerHeaders
open Reference

/-- Allocation identity, when owned, and the accessible element count. A byte
    store changes the region without changing this descriptor. -/
def tag : Option Value → Option (Option Nat × Nat)
  | some (.owner id cells) => some (some id,cells.size)
  | some (.span cells) => some (none,cells.size)
  | some (.reference (.owner _ cells)) => some (none,cells.size)
  | some (.byteView view) => some (none,view.length)
  | _ => none

def header (s : Slots) (i : Nat) := tag (liveAt s i).toOption

theorem header_congr (same : t[i]? = s[i]?) : header t i = header s i := by
  simp [header,tag,liveAt,same]

end Vive.Core.OwnerHeaders
