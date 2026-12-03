-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Sorting.Code
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Sorting

open Stable (Indices)
open Stable.Scratch (retire)
open Planning (enabled Reservation)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m : Memory} (g : Layout p q v.plan)

include g

private theorem run (unsorted : ¬InOrder v) (s : Bank) : PC p pol q v m 9 (base v s) := by
  obtain ⟨_,plan,mem,ran,post⟩ := Planning.worker (pol := pol) (m := m) (v := v) g.planning
  refine At.call g.plan (g.body.site 9) (·.set 1 (plan.bind Indices.slot)) ran rfl (by exact Nat.le_refl 2)
    (restore_set (by simp) rfl) ?_
  cases plan with
  | none => exact At.finish (g.body.site 14) (args v v.data) rfl ⟨v.data,rfl,.denied unsorted post.reserved⟩
  | some a =>
    obtain ⟨ys,b,call,same,order⟩ := Install.vector (p := p) (pol := pol) (m := mem) g.install v a
      (Nat.le_of_eq post.reserved.size.symm) (post.sorted a rfl)
    refine At.call g.permute (g.body.site 10) (fun s => (s.set 0 (some (.buffer v.cap ys))).set 1 b.slot) call rfl
      (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
    refine Stable.Scratch.drop (g.body.site 11) b rfl ?_
    have eq : retire b mem = retire a mem := by simp [retire,same.size,same.id_]
    rw [eq]
    exact At.finish (g.body.site 12) (args v ys) rfl ⟨ys,rfl,.sorted unsorted post.reserved order⟩

private theorem scan (k : Nat) (pos : 0 < k) (fit : k < UInt64.size)
    (chain : Stable.NaturalRun.Chain v.order v.values false 0 k) (s : Bank) : PC p pol q v m 3 (state v k s) := by
  refine At.lt (g.body.site 3) fit v.limit rfl rfl ?_ ?_
  · intro low
    obtain ⟨_,r,ran,rank⟩ := Compare.worker (v := v) (pol := pol) (m := m) g.comparison (show k-1 < v.n by omega) low (s 4)
    refine At.compute (g.body.site 4) 5 (word_sub (show 1 ≤ k by omega)) rfl ?_
    refine At.call g.cmp (g.body.site 5) (·.put 4 r) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    refine At.eq (g.body.site 6) r rfl ?_ ?_
    · intro desc
      have bad : ¬InOrder v := fun sorted => rank.left.mpr (sorted _ _ (by omega) low) desc
      exact At.rebase (run g bad) rfl
    · intro le
      have sized := Nat.lt_of_le_of_lt low v.limit
      refine At.compute (g.body.site 7) 3 (inc k) rfl (At.jump (g.body.site 8) ?_)
      exact At.rebase (scan (k+1) (by omega) sized (chain.next (rank.left.mp le))) rfl
  · intro done
    have yes : InOrder v := by
      intro i j lt hi
      by_cases eq : i = j
      · subst j; exact v.order.refl _
      · exact chain i j (Nat.zero_le _) (by omega) (by omega)
    exact At.finish (g.body.site 12) (args v v.data) rfl ⟨v.data,rfl,.ready yes⟩
termination_by v.n-k
decreasing_by omega

theorem worker : ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (args v v.data)) m ok (args v ys) after ∧
    Outcome v pol m ok ys after := by
  have output : Produces p pol (Machine.frame q (args v v.data)) m (result v pol m) := by
    refine Produces.start g.body (n := 6) (s := Bank.empty.set 0 v.slot) ?_ rfl
    refine At.write (g.body.site 0) 2 v.n.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 3 1 rfl ?_
    refine At.write (g.body.site 2) 4 1 rfl ?_
    exact At.rebase (scan g 1 (by decide) (by decide) (.short (by decide))) rfl
  obtain ⟨_,ok,_,after,ran,ys,rfl,post⟩ := output
  exact ⟨_,ok,ys,after,ran,post⟩

end Sorting

end ViveProofs.Libraries.Resident.KeySort
