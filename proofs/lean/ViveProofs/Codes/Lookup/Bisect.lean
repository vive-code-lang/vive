-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Probe

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

variable (k : Kernel p q) (a : Input)

private def route (t : Image) (xs : List UInt8) (w : Interval) : Ordering → Option UInt64
  | .lt => search t xs w.lo w.mid
  | .gt => search t xs (w.mid+1) w.hi
  | .eq => t.tags[w.mid]?

private theorem follow (t : Image) (xs : List UInt8) (w : Interval) (more : w.lo < w.hi) :
    search t xs w.lo w.hi = (probe t xs w.mid).bind (route t xs w) := by
  rw [search,if_pos more]
  dsimp only
  unfold Interval.mid
  cases probe t xs ((w.lo+w.hi)/2) with
  | none => rfl
  | some x => cases x <;> rfl

/-- The Reference worker bisects its bucket with exact midpoint arithmetic.
    Every nonterminal comparison strictly decreases the remaining length. -/
theorem Kernel.bisect (filled : 0 < a.len) (lo hi : Nat) (hl : lo < 2^63) (hr : hi < 2^63) (s : Locals) :
    Ends k a 22 (s.interval a ⟨lo,hi⟩) (search k.image a.data lo hi) := by
  let w : Interval := ⟨lo,hi⟩
  have sum : lo+hi < UInt64.size := by change lo+hi < 2^64; omega
  refine k.natLt (k.form.site 22) (left := lo) (right := hi) (by omega) (by omega) rfl rfl ?_ ?_
  · intro ok
    have bound : (lo+hi)/2+1 < UInt64.size := by omega
    have paths : Branches k a w (route k.image a.data w) := by
      constructor
      · intro t
        refine k.write (k.form.site 78) 5 w.mid.toUInt64 rfl ?_
        refine k.jump (k.form.site 79) ?_
        exact k.rebase (bisect filled lo ((lo+hi)/2) hl (by omega)) rfl
      · intro t
        refine k.write (k.form.site 80) 4 (w.mid+1).toUInt64 ?_ ?_
        · rw [←add]
          rfl
        refine k.jump (k.form.site 81) ?_
        exact k.rebase (bisect filled ((lo+hi)/2+1) hi (by omega) hr) rfl
      · exact fun t => k.complete t (by change (lo+hi)/2 < UInt64.size; omega)
    have next := follow k.image a.data w ok
    change search k.image a.data lo hi = _ at next
    rw [next]
    refine k.write (k.form.site 23) 23 (lo+hi).toUInt64 ?_ ?_
    · rw [←add]
      rfl
    refine k.write (k.form.site 24) 6 ((lo+hi)/2).toUInt64 ?_ ?_
    · rw [←half sum]
      rfl
    exact k.rebase (k.examines paths filled bound) rfl
  · intro empty
    rw [search,if_neg empty]
    exact k.refuse
termination_by hi-lo

end ViveProofs.Codes.Lookup
