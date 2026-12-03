-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Direct
import ViveProofs.Libraries.Resident.Stable.Worker.Policies

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)

include valid cmp

private theorem second (cut_ : cut < w.n) (first : RunEnd.Span w 0 w.n cut back) (s : Bank) :
    PC p pol q 9 m (one w cut back s) (result w pol m) := by
  obtain ⟨_,v,ran,post⟩ := RunEnd.worker (pol := pol) (m := m) g.scan valid (Nat.le_refl _) cmp.scan (.inl cut_)
  refine At.call g.run (g.body.site 9) (fun s => (s.set 6 (v.bind fun p => reg p.1)).set 8
    (v.bind fun p => word (RunEnd.bit p.2))) ran rfl (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
  cases v with
  | none => exact At.rebase (decline g valid post) rfl
  | some pair =>
    let r : Parts w := ⟨cut,pair.1,back,pair.2,cut_,first,post⟩
    exact At.rebase (allocation g valid cmp r) rfl

private theorem choice (first : RunEnd.Span w 0 w.n cut back) (s : Bank) :
    PC p pol q 4 m (one w cut back s) (result w pol m) := by
  have len := first.limit
  refine testEq (g.body.site 4) rfl rfl (Nat.lt_of_le_of_lt len w.sized) w.sized ?_ ?_
  · intro eq; subst cut; exact direct g valid first s
  · intro more; exact second g valid cmp (by omega) first s

private theorem first (s : Bank) : PC p pol q 3 m (entry w s) (result w pol m) := by
  obtain ⟨_,v,ran,post⟩ := RunEnd.worker (pol := pol) (m := m) g.scan valid (Nat.le_refl _) cmp.scan (.inr rfl)
  refine At.call g.run (g.body.site 3) (fun s => (s.set 5 (v.bind fun p => reg p.1)).set 7
    (v.bind fun p => word (RunEnd.bit p.2))) ran rfl (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
  cases v with
  | none => exact At.rebase (decline g valid post) rfl
  | some pair => exact At.rebase (choice g valid cmp post) rfl

/-- Every allocation decision flows to a terminating stable sort or
    a permitted comparator refusal, with exact scratch retirement. -/
theorem worker : ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (w.childArgs w.initial)) m ok
    (w.childArgs ys) after ∧ Outcome w pol m ys ok after := by
  have out : Produces p pol (Machine.frame q (w.childArgs w.initial)) m (result w pol m) := by
    refine Produces.start g.body (n := 14) (s := w.child w.initial Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 13 0 rfl ?_
    refine At.write (g.body.site 1) 12 w.n.toUInt64 rfl ?_
    refine openSlice (g.body.site 2) valid rfl rfl rfl ?_
    exact At.rebase (first g valid cmp) rfl
  obtain ⟨fuel,ok,_,after,ran,ys,rfl,post⟩ := out
  exact ⟨fuel,ok,ys,after,ran,post⟩

end Sorting

end ViveProofs.Libraries.Resident.Stable
