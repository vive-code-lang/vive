-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Step

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch
open Stable (edge)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows}
  {width k : Nat} (g : Layout p q v.plan) (grants : Grants pol m v.n) (small : width ≤ v.n)

variable (next : width+width < v.n → NextPass p pol q v m (width+width))

include g grants small next in
private theorem advance {src dst : Indices} (buffers : pair m v.n src dst)
    (runs : Runs v.positions dst.map v.n (width+width) 0) (s : Bank) :
    Active p pol q v m 21 (pass v src dst width s) := by
  have bound : v.n < UInt64.size := v.limit
  refine Stable.move (g.body.site 21) (val := .owner src.id_ src.table) rfl ?_
  refine Stable.move (g.body.site 22) (val := .owner dst.id_ dst.table) rfl ?_
  refine Stable.move (g.body.site 23) (val := .owner src.id_ src.table) rfl ?_
  refine At.compute (g.body.site 24) 11 (word_sub small) rfl ?_
  refine At.lt (g.body.site 25) (Nat.lt_of_le_of_lt small bound) (show v.n-width < UInt64.size by omega) rfl rfl ?_ ?_
  · intro less
    refine At.compute (g.body.site 26) 6 (add width width) rfl (At.jump (g.body.site 27) ?_)
    exact At.rebase (next (by omega) dst src buffers.flip runs) rfl
  · intro last
    refine Stable.Scratch.drop (g.body.site 28) src rfl ?_
    have post : Answer v pol m (some dst) (retire src (acquired m v.n)) :=
      .yes (.ready grants.many grants.first grants.next buffers.flip) (runs.complete (by omega))
    exact done (idx := some dst) (g.body.site 29) rfl post

include g grants small next in
private theorem sweep (positive : 0 < width) (k : Nat) (lo : k ≤ v.n) : Sweep p pol q v m width k := by
  intro src dst buffers runs written s
  refine At.lt (g.body.site 11) (Nat.lt_of_le_of_lt lo v.limit) v.limit rfl rfl ?_ ?_
  · intro inside
    have forward := Stable.Edge.inside inside (show 0 < width+width by omega)
    exact compute g small inside (sweep positive _ Stable.Edge.upper) buffers runs written s
  · intro done
    have eq : k = v.n := by omega
    subst k
    exact At.rebase (advance g grants small next buffers written.completed) rfl
termination_by v.n-k
decreasing_by omega

include g grants in
theorem passes (width : Nat) (low : 0 < width) (high : width ≤ v.n) : NextPass p pol q v m width := by
  intro src dst buffers runs s
  have next (lt : width+width < v.n) : NextPass p pol q v m (width+width) := passes _ (by omega) (by omega)
  refine At.write (g.body.site 10) 7 0 rfl ?_
  exact sweep g grants high next low 0 (Nat.zero_le _) src dst buffers runs .initial s
termination_by v.n-width
decreasing_by omega

end Planning

end ViveProofs.Libraries.Resident.KeySort
