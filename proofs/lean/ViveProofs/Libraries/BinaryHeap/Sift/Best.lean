-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Sift.Code

namespace ViveProofs.Libraries.BinaryHeap.Sift

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

theorem best (g : Layout p q k) (a : Ready k xs) (len : n+b≤xs.size) (branch : i<n/2)
    (next : ∀ j, Best k.order (window xs b) n i j → Runs p pol q m P 15 (picked cap xs b start n i j)) :
    Runs p pol q m P 3 (active cap xs b start n i) := by
  let l := 2*i+1
  let r := 2*i+2
  have low : l<n := by unfold l;omega
  have hi : r≤n := by unfold r;omega
  have width := a.width
  intro s
  refine At.bin (g.body.site 3) (double i) rfl ?_
  refine At.bin (g.body.site 4) (add (2*i) 1) rfl ?_
  refine At.bin (g.body.site 5) (add l 1) rfl ?_
  refine At.bin (g.body.site 6) (offset b l) rfl ?_
  refine At.lt (g.body.site 7) (i:=r) (j:=n) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    obtain ⟨_,c,ran,cmp⟩ := Compare.worker (m:=m) (pol:=pol) (cap:=cap) g.inner a
      (show l+b<xs.size by omega) (show r+b<xs.size by omega)
    refine At.bin (g.body.site 8) (offset b r) rfl ?_
    refine At.clear (g.body.site 9) 10 rfl ?_
    refine At.borrow (g.body.site 10) (.buffer cap xs) rfl ?_
    refine At.call g.target (g.body.site 11) (·.put 10 c) ran rfl (restore_set rfl) ?_
    refine At.clear (g.body.site 26) 13 rfl ?_
    refine At.zero (g.body.site 12) c rfl ?_ ?_
    · intro lower
      refine At.set (g.body.site 13) r.toUInt64 rfl ?_
      refine At.set (g.body.site 14) (r+b).toUInt64 rfl ?_
      exact At.rebase (next r (.right inside (cmp.three.lower lower))) rfl
    exact fun keep => At.rebase (next l (.left low (fun _ => cmp.three.right keep))) rfl
  intro end_
  exact At.rebase (next l (.left low (fun h => by unfold r at end_;omega))) rfl

end ViveProofs.Libraries.BinaryHeap.Sift
