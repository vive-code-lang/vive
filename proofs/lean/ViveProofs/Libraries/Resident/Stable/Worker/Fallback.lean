-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Normalize

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)

include valid cmp in
private theorem localMerge (s : Bank) : PC p pol q 29 m (parts w w.initial r s) (localResult w m) := by
  have stop := Nat.lt_of_le_of_lt r.next.limit w.sized
  refine testEq (g.body.site 29) rfl rfl stop w.sized ?_ ?_
  · intro done; exact normalize g valid cmp r done s
  · intro _
    obtain ⟨_,ok,ys,ran,post⟩ := InPlace.worker (pol := pol) (m := m) g.bottomUp cmp.bottomUp valid r.nonempty
    refine At.call g.fallback (g.body.site 36) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 5)
      (restore_set (by simp) rfl) ?_
    cases ok with
    | false => exact At.finish (g.body.site 41) (w.childArgs ys) rfl ⟨ys,rfl,rfl,post⟩
    | true => exact At.finish (g.body.site 37) (w.childArgs ys) rfl ⟨ys,rfl,rfl,post⟩

include valid cmp in
theorem fallback (route : Scratch.Path) (allowed : route.possible m pol w.n)
    (local_ : route.fallback = true) (s : Bank) :
    PC p pol q 28 (route.after m) (sharedView w r s) (result w pol m) := by
  refine dropSlice (g.body.site 28) w w.initial rfl ?_
  refine At.weaken (At.rebase (localMerge g valid cmp r) rfl) ?_
  intro ok slots mem end_
  obtain ⟨ys,eq,after,post⟩ := end_
  exact ⟨ys,eq,post,route,allowed,after,fun _ => .inl local_⟩

end Sorting

end ViveProofs.Libraries.Resident.Stable
