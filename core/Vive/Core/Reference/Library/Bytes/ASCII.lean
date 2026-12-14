-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core.Reference.Library.Bytes.ASCII

def seek (data : Nat → UInt8) (start : Nat) : Nat → Nat
  | 0 => start
  | n+1 => if (data start).toNat<128 then seek data (start+1) n else start

theorem found (data : Nat → UInt8) (a n : Nat) :
    let p := seek data a n
    a≤p ∧ p≤a+n ∧ (∀ j, a≤j → j<p → (data j).toNat<128) ∧ (p<a+n → 128≤(data p).toNat) := by
  induction n generalizing a with
  | zero => simp [seek]; omega
  | succ n ih =>
    dsimp only; rw [seek]; split
    · obtain ⟨lo,hi,clean,last⟩ := ih (a+1)
      refine ⟨by omega,by omega,?_,fun h => last (by omega)⟩
      intro j le lt
      by_cases same : j=a
      · subst j; assumption
      · exact clean j (by omega) lt
    · refine ⟨by omega,by omega,fun _ _ _ => by omega,fun _ => by omega⟩

end Vive.Core.Reference.Library.Bytes.ASCII
