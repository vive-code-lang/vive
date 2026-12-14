-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.RunIndices.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunIndices

variable {p : Checked} {q : CheckedProc} {xs : Indices} {pol : RunPolicy} {m : Memory} {lo hi : Nat}
  (body : Layout q) (size : hi ≤ xs.size) (fit : hi < UInt64.size)

include body size fit

private theorem loop (i : Nat) (low : lo ≤ i) (le : i ≤ hi) (rev : UInt64) (prev : Counts lo hi i rev)
    (filled : Filling xs ys back lo hi i) (s : Bank) :
    At p pol q 7 2 m (state ys lo hi back i rev s) (result xs lo hi back m) := by
  have bound := Nat.lt_of_le_of_lt le fit
  refine At.lt (body.site 2) bound fit rfl rfl ?_ ?_
  · intro inside
    let j := index_ lo hi back i
    have pick {P} (next : At p pol q 7 7 m ((state ys lo hi back i rev s).put 6 j.toUInt64) P) :
        At p pol q 7 3 m (state ys lo hi back i rev s) P := by
      rw [prev inside] at next ⊢
      cases back
      · exact At.advance (body.site 3) (ok:=false) rfl (At.set (body.site 6) i.toUInt64 rfl next)
      · exact At.advance (body.site 3) (ok:=true) rfl (At.set (body.site 4) _ rfl (At.jump (body.site 5) next))
    refine pick ?_
    have ok : i < ys.size := by rw [filled.changed.size]; exact Nat.lt_of_lt_of_le inside size
    refine Indices.store (body.site 7) ys (j := j) rfl rfl rfl ok bound ?_
    refine At.bin (body.site 8) (inc i) rfl ?_
    refine At.write (body.site 9) 5 (rev-1) rfl (At.jump (body.site 10) ?_)
    exact At.rebase (loop (i+1) (by omega) inside (rev-1) (prev.next low) (filled.update ⟨low,inside⟩ size fit)) rfl
  · intro end_
    have eq : i = hi := by omega
    rw [eq] at filled
    exact At.finish (body.site 11) (args ys lo hi back) rfl ⟨ys,rfl,rfl,rfl,filled⟩
termination_by hi-i

theorem worker (low : lo ≤ hi) : ∃ cost ys, Returns p pol cost (Machine.frame q (args xs lo hi back)) m
    true (args ys lo hi back) m ∧ Filling xs ys back lo hi hi := by
  have out : Produces p pol (Machine.frame q (args xs lo hi back)) m (result xs lo hi back m) := by
    refine Produces.start body (s := base xs lo hi back Bank.empty) (n := 7) ?_ rfl
    refine At.set (body.site 0) lo.toUInt64 rfl ?_
    refine At.write (body.site 1) 5 (hi.toUInt64-1) rfl ?_
    exact At.rebase (loop (back := back) (ys := xs) body size fit _ (Nat.le_refl lo) low _ .start .start) rfl
  obtain ⟨cost,_,_,_,ran,ys,rfl,rfl,rfl,post⟩ := out
  exact ⟨cost,ys,ran,post⟩

end RunIndices

end ViveProofs.Libraries.Resident.Stable
