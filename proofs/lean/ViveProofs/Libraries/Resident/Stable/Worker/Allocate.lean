-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Fallback
import ViveProofs.Libraries.Resident.Stable.Worker.Plan

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)

open Scratch

include valid cmp

private theorem second (large : 16 < w.n) (first : permits pol m w.n) (s : Bank) :
    PC p pol q 12 (grant m w.n) ((sharedView w r s).set 9 (fresh m w.n).slot) (result w pol m) := by
  let a := fresh m w.n
  let b := fresh (grant m w.n) w.n
  refine Scratch.allocate (g.body.site 12) rfl r.nonempty w.sized ?_ ?_
  · intro ok
    have enough : Enough w pol m := ⟨large,first,ok⟩
    exact planning g valid cmp r enough (IndexPlan.Matches.same a b) s
  · intro denied
    refine Scratch.drop (g.body.site 27) a rfl ?_
    rw [retire_one]
    exact At.rebase (fallback g valid cmp r .secondRefusal ⟨large,first,denied⟩ rfl) rfl

theorem allocation (s : Bank) : PC p pol q 10 m (sharedView w r s) (result w pol m) := by
  refine At.lt (g.body.site 10) (show 16 < UInt64.size by decide) w.sized rfl rfl ?_ ?_
  · intro large
    change 16 < w.n at large
    refine Scratch.allocate (g.body.site 11) rfl r.nonempty w.sized ?_ ?_
    · intro granted; exact second g valid cmp r large granted s
    · intro denied; exact fallback g valid cmp r .firstRefusal ⟨large,denied⟩ rfl s
  · intro small
    change ¬16 < w.n at small
    exact fallback g valid cmp r .small (Nat.le_of_not_gt small) rfl s

end Sorting

end ViveProofs.Libraries.Resident.Stable
