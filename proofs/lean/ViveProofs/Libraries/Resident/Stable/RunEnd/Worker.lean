-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Scan

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo hi : Nat}
  (g : Layout p q) (valid : w.Valid w.initial) (bound : hi ≤ w.n)
  (cmp : Compares Window.sharedArgs p g.cmp.proc w)

private def ready (w : Window) (lo hi : Nat) (s : Bank) :=
  let input := (((s.set 0 (w.slice w.initial)).set 1 w.policyRef).set 2 (reg lo)).set 3 (reg hi)
  let row := ((input.set 4 none).set 5 none).set 6 (reg (lo+1))
  (((row.set 8 none).set 9 none).put 10 1).put 11 0

include valid bound cmp

private theorem delegate (pair : lo+1 < hi) (rank : Rank w.order (w.read w.initial lo) (w.read w.initial (lo+1)) r)
    (back : Bool) (dir : follows back r) (s : Bank) :
    At p pol q 12 (if back then 9 else 13) m (ready w lo hi s) (result w lo hi m) := by
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,post⟩ :=
    scanPair (m:=m) (pol:=pol) g valid bound cmp pair ((match_iff rank).mp dir)
  let answer := fun (k : Nat) => some (k,back)
  let direction := bit back
  cases back
  case' false => refine At.call g.tail (g.body.site 13) (·.set 9 (v.bind reg)) ran rfl (restore_set rfl) ?_
  case' true => refine At.call g.tail (g.body.site 9) (·.set 8 (v.bind reg)) ran rfl (restore_set rfl) ?_
  all_goals
    cases v with
    | none => exact At.finish (g.body.site 17) (args w lo hi none) rfl ⟨none,rfl,rfl,rfl,post⟩
    | some k =>
      refine At.set (g.body.site _) k.toUInt64 rfl ?_
      refine At.set (g.body.site _) direction rfl ?_
      exact At.finish (g.body.site _) (args w lo hi (answer k)) rfl ⟨answer k,rfl,rfl,rfl,post⟩

/-- The reader finds a maximal nondecreasing or strictly decreasing
    initial run. The inputs and memory survive comparator refusal. -/
theorem worker (region : lo < hi ∨ lo = 0) : ∃ fuel v, Returns p pol fuel (Machine.frame q (args w lo hi none)) m
    v.isSome (args w lo hi v) m ∧ response w lo hi v := by
  have high := Nat.lt_of_le_of_lt bound w.sized
  have low : lo+1 < UInt64.size := by rcases region with h | rfl <;> first | omega | decide
  have out : Produces p pol (Machine.frame q (args w lo hi none)) m (result w lo hi m) := by
    let start := (((Bank.empty.set 0 (w.slice w.initial)).set 1 w.policyRef).set 2 (reg lo)).set 3 (reg hi)
    refine Produces.start g.body (s:=start) (n:=12) ?_ rfl
    refine At.set (g.body.site 0) 1 rfl ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    refine At.bin (g.body.site 2) (inc lo) rfl ?_
    refine testLE (g.body.site 3) high low rfl rfl ?_ ?_
    · intro short
      refine At.set (g.body.site 4) hi.toUInt64 rfl ?_
      refine At.set (g.body.site 5) 0 rfl ?_
      exact At.finish (g.body.site 6) (args w lo hi (some (hi,false))) rfl
        ⟨some (hi,false),rfl,rfl,rfl,NaturalRun.Span.short (by omega)⟩
    · intro pair
      obtain ⟨_,r,ran,rank⟩ := cmp pol m w.initial valid lo (lo+1) (by omega) (by omega)
      refine At.call g.cmp (g.body.site 7) (·.set 7 (r.map Value.word)) ran rfl (restore_set rfl) ?_
      cases r with
      | none => exact At.finish (g.body.site 17) (args w lo hi none) rfl ⟨none,rfl,rfl,rfl,rank⟩
      | some r =>
        refine At.eq (g.body.site 8) r rfl ?_ ?_
        · intro down; exact At.rebase (delegate g valid bound cmp pair rank true down) rfl
        · intro up; exact At.rebase (delegate g valid bound cmp pair rank false up) rfl
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,post⟩ := out
  exact ⟨_,v,ran,post⟩

end RunEnd

end ViveProofs.Libraries.Resident.Stable
