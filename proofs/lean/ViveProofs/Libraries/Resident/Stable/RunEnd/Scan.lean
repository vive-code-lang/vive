-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Code
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo hi : Nat}
  (g : Layout p q) (valid : w.Valid w.initial) (bound : hi ≤ w.n)
  (cmp : Compares Window.sharedArgs p g.cmp.proc w)

private theorem publish (cut : Span w lo hi (k+1) back) (s : Bank) :
    At p pol g.tail.proc 13 10 m (cursor w lo hi back k s) (result w lo hi m (tailArgs w lo hi back)) := by
  refine At.bin (g.scan.site 10) (inc k) rfl ?_
  refine At.set (g.scan.site 11) (k+1).toUInt64 rfl ?_
  refine At.set (g.scan.site 12) (bit back) rfl ?_
  exact At.finish (g.scan.site 13) (tailArgs w lo hi back (some (k+1,back))) rfl ⟨some (k+1,back),rfl,rfl,rfl,cut⟩

include valid bound cmp

private theorem scan (back : Bool) (k : Nat) (before : lo < k) (low : k < hi)
    (chain : Chain w back lo (k+1)) (s : Bank) :
    At p pol g.tail.proc 13 1 m (cursor w lo hi back k s) (result w lo hi m (tailArgs w lo hi back)) := by
  have fits := Nat.lt_of_le_of_lt bound w.sized
  refine At.bin (g.scan.site 1) (inc k) rfl ?_
  refine At.lt (g.scan.site 2) (show k+1 < UInt64.size by omega) fits rfl rfl ?_ ?_
  · intro inside
    obtain ⟨_,r,ran,rank⟩ := cmp pol m w.initial valid k (k+1) (by omega) (by omega)
    refine At.bin (g.scan.site 3) (inc k) rfl ?_
    refine At.clear (g.scan.site 4) 10 rfl ?_
    refine At.call g.cmp (g.scan.site 5) (·.set 10 (r.map Value.word)) ran rfl (restore_set rfl) ?_
    cases r with
    | none => exact At.finish (g.scan.site 14) (tailArgs w lo hi back none) rfl ⟨none,rfl,rfl,rfl,rank⟩
    | some r =>
      have more (yes : follows back r) (s : Bank) :
          At p pol g.tail.proc 13 8 m (cursor w lo hi back k s) (result w lo hi m (tailArgs w lo hi back)) := by
        refine At.bin (g.scan.site 8) (inc k) rfl ?_
        refine At.jump (g.scan.site 9) ?_
        exact At.rebase (scan back (k+1) (by omega) inside (chain.next ((match_iff rank).mp yes))) rfl
      have stop (no : ¬follows back r) :=
        publish (pol:=pol) (m:=m) g ⟨by omega,low,by omega,chain,fun _ e => no ((match_iff rank).mpr e)⟩
      refine At.selectEq (g.scan.site 6) r 1 0 rfl rfl rfl ?_ ?_
      all_goals intro dir; cases back
      all_goals first
        | exact At.advance (g.scan.site 7) (ok:=true) rfl (At.rebase (more (by simp [follows,dir])) rfl)
        | exact At.advance (g.scan.site 7) (ok:=false) rfl (At.rebase (stop (by simp [follows,dir])) rfl)
  · intro done
    have cut : Span w lo hi (k+1) back := ⟨by omega,low,by omega,chain,by omega⟩
    exact At.rebase (publish g cut) rfl
termination_by hi-k
decreasing_by omega

theorem scanPair (pair : lo+1 < hi) (edge : NaturalRun.before w.order back (w.read w.initial lo) (w.read w.initial (lo+1))) :
    Produces p pol (Machine.frame g.tail.proc (tailArgs w lo hi back none)) m (result w lo hi m (tailArgs w lo hi back)) := by
  have first : Chain w back lo (lo+1) := .short (Nat.le_refl _)
  refine Produces.start g.scan (s:=initial w lo hi back Bank.empty) (n:=13) ?_ rfl
  refine At.set (g.scan.site 0) (lo+1).toUInt64 rfl ?_
  exact At.rebase (scan g valid bound cmp back (lo+1) (by omega) pair (first.next edge)) rfl

end RunEnd

end ViveProofs.Libraries.Resident.Stable
