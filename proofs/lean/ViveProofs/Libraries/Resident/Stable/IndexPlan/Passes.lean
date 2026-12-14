-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Step

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

theorem move (site : q.code[pc]? = some (.step (.move src dst) y z))
    (source : liveAt (packed n s) src = .ok val)
    (next : At p pol q n y m ((Bank.set s src none).set dst (some val)) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,source,pure,bind,Except.pure,Except.bind,packed_set,-Array.set!_eq_setIfInBounds]

namespace IndexPlan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {policy : Bool} {w : IndexMerge.Reader policy} {a b : Indices} {P : Post} {width k : Nat}
  (g : Planner w p pol q m a b P) (small : width ≤ w.n)

variable (next : width+width < w.n → NextPass w p pol q m a b P (width+width))

include g small next in
private theorem double {src dst : Indices} (buffers : Matches a b src dst)
    (runs : Runs (ordering w) dst.map w.n (width+width) 0) (s : Bank) :
    PC w p pol q 20 m (pass w dst src width s) P := by
  have bound := w.sized
  cases policy <;> (
    refine At.bin (g.site 20) (word_sub small) rfl ?_
    refine testLE (g.site 21) (show w.n-width < UInt64.size by omega) (Nat.lt_of_le_of_lt small bound) rfl rfl ?_ ?_
    · intro last
      exact At.jump (g.site 22) (At.rebase (g.done buffers.flip (runs.complete (by omega))) rfl)
    · intro less
      refine At.bin (g.site 23) (add width width) rfl (At.jump (g.site 24) ?_)
      exact At.rebase (next (by omega) dst src buffers.flip runs) rfl)

include g small next in
private theorem advance {src dst : Indices} (buffers : Matches a b src dst)
    (runs : Runs (ordering w) dst.map w.n (width+width) 0) (s : Bank) :
    PC w p pol q 17 m (pass w src dst width s) P := by
  cases policy <;> (
    refine move (g.site 17) (val := .owner src.id_ src.table) rfl ?_
    refine move (g.site 18) (val := .owner dst.id_ dst.table) rfl ?_
    refine move (g.site 19) (val := .owner src.id_ src.table) rfl ?_
    exact At.rebase (double g small next buffers runs) rfl)

include g small next in
private theorem sweep (positive : 0 < width) (k : Nat) (lo : k ≤ w.n) : Sweep w p pol q m a b P width k := by
  have more (inside : k < w.n) : Sweep w p pol q m a b P width (edge k (width+width) w.n) := by
    have forward := Edge.inside inside (show 0 < width+width by omega)
    exact sweep positive _ Edge.upper
  intro src dst buffers runs written s
  cases policy <;> (
    refine At.lt (g.site 7) (Nat.lt_of_le_of_lt lo w.sized) w.sized rfl rfl ?_ ?_
    · intro inside
      exact compute g small inside (more inside) buffers runs written s
    · intro done
      have eq : k = w.n := by omega
      subst k
      exact At.rebase (advance g small next buffers written.completed) rfl)
termination_by w.n-k
decreasing_by omega

include g in
theorem passes (width : Nat) (low : 0 < width) (high : width ≤ w.n) : NextPass w p pol q m a b P width := by
  intro src dst buffers runs s
  have next (lt : width+width < w.n) : NextPass w p pol q m a b P (width+width) := passes _ (by omega) (by omega)
  cases policy <;> (
    refine At.set (g.site 6) 0 rfl ?_
    exact sweep g high next low 0 (Nat.zero_le _) src dst buffers runs .initial s)
termination_by w.n-width
decreasing_by omega

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
