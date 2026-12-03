-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunEnd.Scan

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo hi : Nat}
  (g : Layout p q) (valid : w.Valid w.initial) (bound : hi ≤ w.n)
  (cmp : Compares Window.sharedArgs p g.cmp.proc w)

include valid bound cmp

def initial (w : Window) (lo hi : Nat) (s : Bank) := (state w lo hi (lo+1) s).set 9 (reg lo)

private theorem classify (pair : lo+1 < hi) (s : Bank) :
    PC p pol q 4 m (initial w lo hi s) (result w lo hi m) := by
  obtain ⟨_,r,ran,rank⟩ := cmp pol m w.initial valid lo (lo+1) (by omega) (by omega)
  refine At.call g.cmp (g.body.site 4) (·.set 6 (r.map Value.word)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases r with
  | none => exact deny g rank rfl
  | some r =>
    have begin_ (back : Bool) (yes : follows back r) : ∀ t, PC p pol q (advance back) m
        (state w lo hi (lo+1) t) (result w lo hi m) := by
      have first : Chain w back lo (lo+1) := .short (Nat.le_refl _)
      exact scan g valid bound cmp back (lo+1) (by omega) pair (first.next ((match_iff rank).mp yes))
    refine At.eq (g.body.site 5) r rfl ?_ ?_
    · intro yes
      refine At.drop (g.body.site 14) r rfl rfl ?_
      exact At.rebase (begin_ true yes) rfl
    · intro no
      refine At.drop (g.body.site 6) r rfl rfl ?_
      exact At.rebase (begin_ false no) rfl

/-- The reader finds a maximal nondecreasing or strictly decreasing
    initial run. The inputs and memory survive comparator refusal. -/
theorem worker (region : lo < hi ∨ lo = 0) : ∃ fuel v, Returns p pol fuel (Machine.frame q (args w lo hi none)) m
    v.isSome (args w lo hi v) m ∧ response w lo hi v := by
  have high := Nat.lt_of_le_of_lt bound w.sized
  have low : lo+1 < UInt64.size := by rcases region with h | rfl <;> first | omega | decide
  have out : Produces p pol (Machine.frame q (args w lo hi none)) m (result w lo hi m) := by
    refine Produces.start g.body (s := base w lo hi Bank.empty) (n := 11) ?_ rfl
    refine At.write (g.body.site 0) 9 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 10 hi.toUInt64 rfl ?_
    refine At.compute (g.body.site 2) 7 (inc lo) rfl ?_
    refine At.lt (g.body.site 3) low high rfl rfl ?_ ?_
    · intro yes; exact At.rebase (classify g valid bound cmp yes) rfl
    · intro no
      refine At.write (g.body.site 28) 4 hi.toUInt64 rfl ?_
      refine At.write (g.body.site 29) 5 0 rfl ?_
      exact At.finish (g.body.site 30) (args w lo hi (some (hi,false))) rfl
        ⟨some (hi,false),rfl,rfl,rfl,NaturalRun.Span.short (by omega)⟩
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,post⟩ := out
  exact ⟨_,v,ran,post⟩

end RunEnd

end ViveProofs.Libraries.Resident.Stable
