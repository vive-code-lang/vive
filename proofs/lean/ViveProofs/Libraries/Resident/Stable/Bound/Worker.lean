-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Bound.Split

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Bound

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  {lo hi pivot l r k : Nat} {up : Bool} {data : Storage} (g : Layout p q)
  (valid : w.Valid data) (size : hi ≤ w.n) (inside : pivot < w.n)
  (comparison : Compares Window.cmpArgs p g.cmp.proc w)
  (sorted : OrderedRange w.order lo hi (w.read data))

include valid size inside comparison sorted

private theorem walk (l r : Nat) : Next p pol q w m data lo hi pivot up l r := by
  intro range s
  have bound := w.sized
  have stop := range.high
  have interval := range.span
  refine At.lt (g.body.site 6) (show l < UInt64.size by omega) (show r < UInt64.size by omega) rfl rfl ?_ ?_
  · intro look
    let k := l + (r-l)/2
    have pos : Within l r k := by unfold Within k; omega
    refine At.compute (g.body.site 7) 13 (word_sub interval) rfl ?_
    refine At.compute (g.body.site 8) 14 (shifted (show r-l < UInt64.size by omega) 1 (by decide)) rfl ?_
    refine At.compute (g.body.site 9) 12 (add l ((r-l)/2)) rfl ?_
    exact At.rebase (split g valid size inside comparison sorted range pos (walk (k+1) r) (walk l k)) rfl
  · intro done
    have last : r = l := by omega
    subst r
    refine At.write (g.body.site 20) 8 l.toUInt64 rfl ?_
    exact At.finish (g.body.site 21) (args w data lo hi pivot up (some l)) rfl ⟨some l,rfl,rfl,rfl,range⟩
termination_by r-l
decreasing_by all_goals omega

theorem worker (within : lo ≤ hi) : ∃ fuel v, Returns p pol fuel (Machine.frame q (args w data lo hi pivot up none)) m
    v.isSome (args w data lo hi pivot up v) m ∧ response w data lo hi pivot up v := by
  have out : Produces p pol (Machine.frame q (args w data lo hi pivot up none)) m (result w data lo hi pivot up m) := by
    refine Produces.start g.body (s := base w data lo hi pivot up Bank.empty) (n := 19) ?_ (by
      apply Array.toList_inj.mp
      simp only [args,Array.toList_append,Array.toList_replicate,packed,List.toList_toArray]
      rfl)
    refine At.write (g.body.site 0) 15 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 16 hi.toUInt64 rfl ?_
    refine At.write (g.body.site 2) 17 pivot.toUInt64 rfl ?_
    refine At.write (g.body.site 3) 18 (bit up) rfl ?_
    refine At.write (g.body.site 4) 10 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 5) 11 hi.toUInt64 rfl ?_
    exact At.rebase (walk (up := up) g valid size inside comparison sorted lo hi (.start within)) rfl
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,post⟩ := out
  exact ⟨_,v,ran,post⟩

end Bound

end ViveProofs.Libraries.Resident.Stable
