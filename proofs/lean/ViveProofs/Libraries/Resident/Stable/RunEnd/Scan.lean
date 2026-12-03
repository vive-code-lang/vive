-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Sites

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo hi : Nat}
  (g : Layout p q) (valid : w.Valid w.initial) (bound : hi ≤ w.n)
  (cmp : Compares Window.sharedArgs p g.cmp.proc w)

include valid bound cmp

private theorem compare {back : Bool} (before : lo < k) (inside : k+1 < hi)
    (chain : Chain w back lo (k+1)) (next : Goes p pol q m w lo hi back (k+1)) (s : Bank) :
    PC p pol q (advance back+2) m (state w lo hi (k+1) s) (result w lo hi m) := by
  have sites := g.sites back
  obtain ⟨_,r,ran,rank⟩ := cmp pol m w.initial valid k (k+1) (by omega) (by omega)
  have dec : (k+1).toUInt64 - 1 = k.toUInt64 := by simp
  refine At.compute sites.prev 8 dec rfl ?_
  refine At.call g.cmp sites.call (·.set 6 (r.map Value.word)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases r with
  | none => exact deny g rank rfl
  | some r =>
    refine sites.choose (r := r) rfl ?_ ?_
    · intro yes
      refine At.drop sites.clear r rfl rfl (At.jump sites.branch ?_)
      have longer : Chain w back lo (k+1+1) := chain.next ((match_iff rank).mp yes)
      exact At.rebase (next longer) rfl
    · intro no
      have cut : Span w lo hi (k+1) back :=
        ⟨by omega,by omega,by omega,chain,fun _ e => no ((match_iff rank).mpr e)⟩
      exact At.rebase (publish g cut (word r)) rfl

theorem scan (back : Bool) (k : Nat) (before : lo < k) (low : k < hi) : Goes p pol q m w lo hi back k := by
  intro chain s
  have sites := g.sites back
  have fits := Nat.lt_of_le_of_lt bound w.sized
  refine At.compute sites.inc_ 7 (inc k) rfl ?_
  refine At.lt sites.test (show k+1 < UInt64.size by omega) fits rfl rfl ?_ ?_
  · intro inside
    exact At.rebase (compare g valid bound cmp before inside chain (scan back (k+1) (by omega) inside)) rfl
  · intro done
    have cut : Span w lo hi (k+1) back := ⟨by omega,low,by omega,chain,by omega⟩
    exact At.rebase (publish g cut none) rfl
termination_by hi-k

end RunEnd

end ViveProofs.Libraries.Resident.Stable
