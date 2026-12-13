-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Sites
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo hi : Nat}
  (g : Layout p q) (valid : w.Valid w.initial) (bound : hi ≤ w.n)
  (cmp : Compares Window.sharedArgs p g.cmp.proc w)

include valid bound cmp

private theorem compare {back : Bool} (before : lo < k) (inside : k+1 < hi)
    (chain : Chain w back lo (k+1)) (next : Goes p pol q m w lo hi back (k+1)) (s : Bank) :
    PC p pol q (start back+4) m (state w lo hi (k+1) s) (result w lo hi m) := by
  obtain ⟨_,r,ran,rank⟩ := cmp pol m w.initial valid k (k+1) (by omega) (by omega)
  have dec : (k+1).toUInt64 - 1 = k.toUInt64 := by simp
  refine At.bin (g.site back 4) dec rfl ?_
  refine At.call g.cmp (g.site back 5) (·.set 6 (r.map Value.word)) ran rfl
    (restore_set rfl) ?_
  cases r with
  | none => exact deny g rank rfl
  | some r =>
    refine branch (g.site back 6) (r := r) rfl ?_ ?_
    · intro yes
      refine At.drop (g.site back 0) r rfl ?_
      have longer : Chain w back lo (k+1+1) := chain.next ((match_iff rank).mp yes)
      exact At.rebase (next longer) rfl
    · intro no
      have cut : Span w lo hi (k+1) back :=
        ⟨by omega,by omega,by omega,chain,fun _ e => no ((match_iff rank).mpr e)⟩
      exact At.rebase (publish g cut (word r)) rfl

theorem scan (back : Bool) (k : Nat) (before : lo < k) (low : k < hi) : Goes p pol q m w lo hi back k := by
  intro chain s
  have fits := Nat.lt_of_le_of_lt bound w.sized
  refine At.bin (g.site back 1) (inc k) rfl ?_
  refine testLE (g.site back 2) fits (show k+1 < UInt64.size by omega) rfl rfl ?_ ?_
  · intro done
    have cut : Span w lo hi (k+1) back := ⟨by omega,low,by omega,chain,by omega⟩
    exact At.jump (g.site back 3) (At.rebase (publish g cut none) rfl)
  · intro inside
    exact At.rebase (compare g valid bound cmp before inside chain (scan back (k+1) (by omega) inside)) rfl
termination_by hi-k

end RunEnd

end ViveProofs.Libraries.Resident.Stable
