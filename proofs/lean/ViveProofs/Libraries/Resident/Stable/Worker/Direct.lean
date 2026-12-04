-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Allocate

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)

private theorem immediate (ok : Completed w w.initial ys 0 w.n true) : Outcome w pol m ys true m :=
  ⟨ok,.direct,True.intro,rfl,by simp⟩

private theorem reflection (xs : Sequence α) (n : Nat) : Mirror.reflected xs n = xs ∘ reflect 0 n := by
  funext i
  simp [Mirror.reflected,Mirror.index,reflect]

include g valid in
theorem direct (run_ : RunEnd.Span w 0 w.n w.n back) (s : Bank) :
    PC p pol q 5 m (one w w.n back s) (result w pol m) := by
  refine dropSlice (g.body.site 5) w w.initial rfl ?_
  refine test (g.body.site 6) (flag := back) rfl ?_ ?_
  · intro no
    have sorted := run_.chain
    rw [no] at sorted
    exact done (immediate (forward valid sorted)) (g.body.site 26) rfl
  · intro yes
    refine Mirror.step (g.body.site 7) valid rfl rfl rfl ?_
    intro ys current reversed
    have sorted := run_.chain
    rw [yes] at sorted
    have post := backward current sorted (Mirror.edits reversed) (reversed.trans (reflection _ _))
    exact done (immediate post) (g.body.site 8) rfl

include g valid in
theorem decline (deny : w.mayRefuse) (s : Bank) : PC p pol q 40 m (view w s) (result w pol m) := by
  have no : Outcome w pol m w.initial false m := ⟨.no valid .same deny,.direct,True.intro,rfl,fun _ => .inr rfl⟩
  refine dropSlice (g.body.site 40) w w.initial rfl ?_
  exact done no (g.body.site 41) rfl

end Sorting

end ViveProofs.Libraries.Resident.Stable
