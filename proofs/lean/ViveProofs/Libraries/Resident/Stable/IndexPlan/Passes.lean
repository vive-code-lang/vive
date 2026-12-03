-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Step

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

theorem move (site : q.code[pc]? = some (.step (.move src dst) y z))
    (source : liveAt (packed n s) src = .ok val)
    (next : At p pol q n y m ((Bank.set s src none).set dst (some val)) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,source,pure,bind,Except.pure,Except.bind,Keys.packed_set,-Array.set!_eq_setIfInBounds]

namespace IndexPlan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {w : Window} {a b : Indices} {width k : Nat}
  (g : Setup p q w a b) (small : width ≤ w.n)

variable (next : width+width < w.n → NextPass p pol q m w a b (width+width))

include g small next in
private theorem advance {src dst : Indices} (buffers : Matches a b src dst)
    (runs : Runs (Merge.ordering w) dst.map w.n (width+width) 0) (s : Bank) :
    PC p pol q 18 m (pass w src dst width s) (result w a b m) := by
  have bound := w.sized
  refine move (g.body.site 18) (val := .owner src.id_ src.table) rfl ?_
  refine move (g.body.site 19) (val := .owner dst.id_ dst.table) rfl ?_
  refine move (g.body.site 20) (val := .owner src.id_ src.table) rfl ?_
  refine At.compute (g.body.site 21) 9 (word_sub small) rfl ?_
  refine At.lt (g.body.site 22) (Nat.lt_of_le_of_lt small bound) (show w.n-width < UInt64.size by omega) rfl rfl ?_ ?_
  · intro less
    refine At.compute (g.body.site 23) 7 (add width width) rfl (At.jump (g.body.site 24) ?_)
    exact At.rebase (next (by omega) dst src buffers.flip runs) rfl
  · intro last
    exact At.finish (g.body.site 25) (args w dst src) rfl
      ⟨dst,src,rfl,rfl,buffers.flip,fun _ => runs.complete (by omega),by simp⟩

include g small next in
private theorem sweep (positive : 0 < width) (k : Nat) (lo : k ≤ w.n) : Sweep p pol q m w a b width k := by
  intro src dst buffers runs written s
  refine At.lt (g.body.site 8) (Nat.lt_of_le_of_lt lo w.sized) w.sized rfl rfl ?_ ?_
  · intro inside
    have forward := Edge.inside inside (show 0 < width+width by omega)
    exact compute g small inside (sweep positive _ Edge.upper) buffers runs written s
  · intro done
    have eq : k = w.n := by omega
    subst k
    exact At.rebase (advance g small next buffers written.completed) rfl
termination_by w.n-k
decreasing_by omega

include g in
theorem passes (width : Nat) (low : 0 < width) (high : width ≤ w.n) : NextPass p pol q m w a b width := by
  intro src dst buffers runs s
  have next (lt : width+width < w.n) : NextPass p pol q m w a b (width+width) := passes _ (by omega) (by omega)
  refine At.write (g.body.site 7) 8 0 rfl ?_
  exact sweep g high next low 0 (Nat.zero_le _) src dst buffers runs .initial s
termination_by w.n-width
decreasing_by omega

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
