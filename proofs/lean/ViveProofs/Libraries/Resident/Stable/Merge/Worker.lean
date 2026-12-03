-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Compare

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Merge

variable {p : Checked} {q : CheckedProc} {w : Window} {src dst : Indices}
  {lo mid hi i j k : Nat} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (h : Valid w src lo mid hi) (fits : hi ≤ dst.size)
  (here : Gathering w src dst lo mid hi i j k) (more : More w src p pol q m lo mid hi (k+1))

variable (cmp : Compares Window.sharedArgs p g.cmp.proc w)

include h cmp in
private theorem loop (k : Nat) : More w src p pol q m lo mid hi k := by
  intro i j dst fits here s
  have mid_ := Nat.lt_of_le_of_lt h.pair.hi h.sized
  have right_ := Nat.lt_of_le_of_lt here.j_high h.sized
  have step (_ : k < hi) : More w src p pol q m lo mid hi (k+1) := loop (k+1)
  refine At.lt (g.body.site 6) (Nat.lt_of_le_of_lt here.i_high mid_) mid_ rfl rfl ?_ ?_
  · intro a
    have next := step (here.room (.inl a))
    refine At.lt (g.body.site 7) right_ h.sized rfl rfl ?_ ?_
    · intro b
      exact both g h fits here next cmp a b s
    · intro no
      have low := Nat.lt_of_lt_of_le a h.pair.hi
      refine Indices.load (g.body.site 16) src rfl rfl (Nat.lt_of_lt_of_le low h.input) (Nat.lt_trans low h.sized) ?_
      exact left g h fits here next a (by intro b; omega) s
  · intro no
    refine At.lt (g.body.site 21) right_ h.sized rfl rfl ?_ ?_
    · intro b
      have next := step (here.room (.inr b))
      refine Indices.load (g.body.site 22) src rfl rfl (Nat.lt_of_lt_of_le b h.input) (Nat.lt_trans b h.sized) ?_
      exact right g h fits here next b (by intro a; omega) s
    · intro done
      have full := here.done ⟨by omega,by omega⟩
      exact At.finish (g.body.site 27) (args w src dst lo mid hi) rfl ⟨dst,rfl,rfl,.refl,fun _ => full,by simp⟩
termination_by hi-k

include h fits cmp in
/-- A merge only writes the index buffer. On success the combined
    run orders by key and original position. A comparator refusal
    can leave a partially written index range. -/
theorem worker : ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (args w src dst lo mid hi)) m ok
    (args w src ys lo mid hi) m ∧ Response w dst ys lo hi ok := by
  have out : Produces p pol (Machine.frame q (args w src dst lo mid hi)) m (result w src dst lo mid hi m) := by
    refine Produces.start g.body (n := 16) (s := base w src dst lo mid hi Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 13 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 14 mid.toUInt64 rfl ?_
    refine At.write (g.body.site 2) 15 hi.toUInt64 rfl ?_
    refine At.write (g.body.site 3) 8 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 4) 9 mid.toUInt64 rfl ?_
    refine At.write (g.body.site 5) 10 lo.toUInt64 rfl ?_
    exact At.rebase (loop g h cmp lo lo mid dst fits (Progress.initial h.pair)) rfl
  obtain ⟨n,ok,_,_,ran,ys,rfl,rfl,post⟩ := out
  exact ⟨n,ok,ys,ran,post⟩

end Merge

end ViveProofs.Libraries.Resident.Stable
