import Vive.Values.Run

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
