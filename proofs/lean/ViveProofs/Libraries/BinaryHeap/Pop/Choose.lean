-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Pop.Code

namespace ViveProofs.Libraries.BinaryHeap.Pop

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

theorem choose (g : Layout p q key) (a : Ready key xs) (len : n≤xs.size) (branch : i<n/2)
    (next : ∀ j, Best key.order (contents xs) n i j → Runs p pol q m P 22 (picked cap xs x n i j)) :
    Runs p pol q m P 14 (active cap xs x n i) := by
  let l := 2*i+1
  let r := 2*i+2
  have low : l<n := by unfold l;omega
  have hi : r≤n := by unfold r;omega
  have width := a.width
  intro s
  refine At.bin (g.body.site 14) (show 2*i.toUInt64=(2*i).toUInt64 by simp) rfl ?_
  refine At.bin (g.body.site 15) (add (2*i) 1) rfl ?_
  refine At.bin (g.body.site 16) (add l 1) rfl ?_
  refine At.lt (g.body.site 17) (i:=r) (j:=n) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    obtain ⟨_,c,ran,cmp⟩ := Compare.worker (m:=m) (pol:=pol) (cap:=cap) g.rank a
      (Nat.lt_of_lt_of_le low len) (Nat.lt_of_lt_of_le inside len)
    refine At.clear (g.body.site 18) 9 rfl ?_
    refine At.borrow (g.body.site 19) (.buffer cap xs) rfl ?_
    refine At.call g.compare (g.body.site 20) (·.put 9 c) ran rfl (restore_set rfl) ?_
    refine At.clear (g.body.site 30) 11 rfl ?_
    refine At.selectEq (g.body.site 21) c r.toUInt64 l.toUInt64 rfl rfl rfl ?_ ?_
    · exact fun yes => At.rebase (next r (.right inside (cmp.three.lower yes))) rfl
    exact fun no => At.rebase (next l (.left low (fun _ => cmp.three.right no))) rfl
  intro end_
  exact At.rebase (next l (.left low (fun h => by unfold r at end_;omega))) rfl

end ViveProofs.Libraries.BinaryHeap.Pop
