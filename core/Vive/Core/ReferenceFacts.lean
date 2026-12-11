import Vive.Core.Reference.Operands

namespace Vive.Core.Reference

theorem CallInventory.value_eq_join (s : Slots) (i : Nat) : s[i]! = s[i]?.join := by
  rw [getElem!_def]
  cases s[i]? <;> rfl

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

theorem readArg_reg_inside (read : readArg s (.reg i) = .ok w) : i < s.size :=
  (Array.getElem?_eq_some_iff.mp (readArg_reg_iff.mp read)).1

theorem readArg_set_word_self {s : Slots} (inside : i < s.size) (w : UInt64) :
    readArg (s.set! i (some (.word w))) (.reg i) = .ok w := by
  apply readArg_reg_iff.mpr
  simp [Array.set!_eq_setIfInBounds, inside]

theorem liveAt_set_self {s : Slots} (bound : i < s.size) (v : Value) : liveAt (s.set! i (some v)) i = .ok v := by
  simp [liveAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt bound]

theorem liveAt_set_other {s : Slots} (away : d ≠ i) : liveAt (s.set! d v) i = liveAt s i := by
  simp [liveAt, Array.set!_eq_setIfInBounds, away]

/-- Reading a word storage slot and asking for its length observe the same
    subarray, including a borrowed owner and a span with a nonzero start. -/
theorem readLength_of_readWords (h : readWords s i = .ok xs) : readLength s i = .ok xs.size := by
  cases found : liveAt s i with
  | error => simp [readWords,found,bind,Except.bind] at h
  | ok v =>
    cases v <;> simp [readWords,readLength,found,bind,Except.bind,pure,Except.pure] at h ⊢
    all_goals try (subst xs; simp [Array.toSubarray,Subarray.size])
    case reference v =>
      cases v <;> simp [readWords,readLength,found,bind,Except.bind,pure,Except.pure] at h ⊢
      subst xs; simp [Array.toSubarray,Subarray.size]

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
