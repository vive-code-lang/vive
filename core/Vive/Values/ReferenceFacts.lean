import Vive.Values.Reference.Operations

namespace Vive.Values.Reference

/-- Reading a word storage slot and asking for its length observe the same
    subarray, including a borrowed owner and a span with a nonzero start. -/
theorem readLength_of_readWords (h : readWords s i = .ok xs) : readLength s m i = .ok xs.size := by
  cases found : liveAt s i with
  | error => simp [readWords,found,bind,Except.bind] at h
  | ok v =>
    cases v <;> simp [readWords,readLength,found,bind,Except.bind,pure,Except.pure] at h ⊢
    all_goals try (subst xs; simp [Array.toSubarray,Subarray.size])
    case reference v =>
      cases v <;> simp [readWords,readLength,found,bind,Except.bind,pure,Except.pure] at h ⊢
      subst xs; simp [Array.toSubarray,Subarray.size]

end Vive.Values.Reference

namespace Vive.Values.OwnerHeaders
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

end Vive.Values.OwnerHeaders
