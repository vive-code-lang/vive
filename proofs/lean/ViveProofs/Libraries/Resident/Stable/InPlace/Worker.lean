-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.InPlace.Step

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace InPlace

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  {width k : Nat} {data : Storage} (g : Layout p q) (cmp : Splice.Comparisons g.splice w)

variable (small : width ≤ w.n) (next : width+width < w.n → Start p pol q w m (width+width))

include g small next in
private theorem again (valid : w.Valid data) (runs : RunsOf w data (width+width) 0) (s : Bank) :
    PC p pol q 12 m (pass w data width s) (result w data m) := by
  have limit := w.sized
  refine At.compute (g.body.site 12) 7 (word_sub small) rfl ?_
  refine At.lt (g.body.site 13) (Nat.lt_of_le_of_lt small limit) (show w.n-width < UInt64.size by omega) rfl rfl ?_ ?_
  · intro more
    refine At.compute (g.body.site 14) 5 (add width width) rfl (At.jump (g.body.site 15) ?_)
    exact At.rebase (next (by omega) data valid runs) rfl
  · intro last
    have sorted := Series.values (Runs.complete runs (by omega))
    exact At.finish (g.body.site 16) (args w data) rfl ⟨data,rfl,rfl,.yes valid .same sorted⟩

include g cmp small next in
private theorem sweep (nonzero : 0 < width) (k : Nat) (lo : k ≤ w.n) : Sweep p pol q w m width k := by
  intro xs valid runs filled s
  have limit := w.sized
  refine At.compute (g.body.site 3) 7 (word_sub lo) rfl ?_
  refine At.lt (g.body.site 4) (Nat.lt_of_le_of_lt small limit) (show w.n-k < UInt64.size by omega) rfl rfl ?_ ?_
  · intro active
    have progress := Edge.inside (show k < w.n by omega) (show 0 < width+width by omega)
    have more := sweep nonzero (edge k (width+width) w.n) Edge.upper
    exact At.rebase (prepare g cmp more (by omega) valid runs filled) rfl
  · intro done
    have complete := filled (w.read xs) .same (Series.rest runs lo (by omega))
    exact At.rebase (again g small next valid complete) rfl
termination_by w.n-k
decreasing_by omega

include g cmp in
private theorem all (width : Nat) (pos : 0 < width) (high : width ≤ w.n) : Start p pol q w m width := by
  intro xs valid runs s
  have next (lt : width+width < w.n) : Start p pol q w m (width+width) := all _ (by omega) (by omega)
  refine At.write (g.body.site 2) 6 0 rfl ?_
  exact sweep g cmp high next pos 0 (Nat.zero_le _) xs valid runs .start s
termination_by w.n-width
decreasing_by omega

include g cmp in
/-- The fallback makes no scratch allocation. Every ordinary
    return, including a partial merge, retains equal-key order. -/
theorem worker (valid : w.Valid data) (nonempty : 0 < w.n) : ∃ fuel ok ys,
    Returns p pol fuel (Machine.frame q (args w data)) m ok (args w ys) m ∧ Completed w data ys 0 w.n ok := by
  have out : Produces p pol (Machine.frame q (args w data)) m (result w data m) := by
    refine Produces.start g.body (n := 12) (s := base w data Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 11 w.n.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 5 1 rfl ?_
    exact At.rebase (all g cmp 1 (by decide) nonempty data valid Series.seed) rfl
  obtain ⟨fuel,ok,_,_,ran,ys,rfl,rfl,post⟩ := out
  exact ⟨fuel,ok,ys,ran,post⟩

end InPlace

end ViveProofs.Libraries.Resident.Stable
