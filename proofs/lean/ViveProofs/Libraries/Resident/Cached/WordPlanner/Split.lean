-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Code

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

open KeySort (Rows)
open Stable (Indices)
open KeySort.Direction (Class Matches)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m : Memory} (g : Layout p q v.plan)

include g

private theorem choose (r : Split v) (s : Bank) : PC p pol q v m 14 m (split r s) := by
  have len := r.two.limit
  have many := r.between
  refine testEq (g.body.site 14) rfl rfl (Nat.lt_of_le_of_lt len v.limit) v.limit ?_ ?_
  · intro eq
    obtain ⟨_,t,_,ran,post⟩ := Merge.worker (pol:=pol) (m:=m) g.calls.whole (r.data eq)
    refine At.call g.calls.merge (g.body.site 15) (·.set 7 (t.bind Indices.slot)) ran rfl (by exact Nat.le_refl 6)
      (restore_set (by simp) rfl) ?_
    exact At.rebase (endMixed g (g.body.site 16) t (.paired r eq post)) rfl
  · intro no
    obtain ⟨_,t,_,ran,post⟩ := Radix.Worker.worker (pol:=pol) (m:=m) g.calls.many r.key (by omega)
    refine At.call g.calls.radix (g.body.site 17) (·.set 7 (t.bind Indices.slot)) ran rfl (by exact Nat.le_refl 2)
      (restore_set (by simp) rfl) ?_
    exact At.rebase (endMixed g (g.body.site 18) t (.radix r (by omega) post)) rfl

def entry (v : Rows) (dir : Class) := (state v dir none Bank.empty).set 13 (reg 0)

def second (v : Rows) (mid : Nat) (left : Bool) :=
  (((entry v .mixed).set 2 (reg mid)).set 5 (reg (Runs.flag left))).set 8 (reg v.n)

private theorem scanSecond (dir : Matches v .mixed) (fst : Stable.NaturalRun.Span v.order v.values 0 v.n k b) :
    PC p pol q v m 9 m (second v k b) := by
  obtain ⟨_,j,c,ran,snd⟩ := Runs.worker (pol:=pol) (m:=m) (v:=v) g.calls.left g.word (middle dir fst).2
  let r : Split v := ⟨g.word,dir,k,j,b,c,fst,snd⟩
  refine At.call g.calls.first (g.body.site 9) (fun s => (s.set 11 (reg j)).set 12 (reg (Runs.flag c))) ran rfl
    (by exact Nat.le_refl 5) (restore_pair (by simp) (by simp) rfl) ?_
  refine At.write (g.body.site 10) 3 j.toUInt64 rfl ?_
  refine At.clear (g.body.site 11) 11 rfl ?_
  refine At.write (g.body.site 12) 6 (Runs.flag c).toUInt64 rfl ?_
  refine At.clear (g.body.site 13) 12 rfl ?_
  exact At.rebase (choose g r) rfl

theorem scan (dir : Matches v .mixed) : PC p pol q v m 3 m (entry v .mixed) := by
  have small : 0 < v.n := Nat.lt_of_not_ge (fun le => dir.1 (.short (by omega)))
  obtain ⟨_,k,b,ran,first⟩ := Runs.worker (pol:=pol) (m:=m) (v:=v) g.calls.left g.word small
  refine At.write (g.body.site 3) 8 v.n.toUInt64 rfl ?_
  refine At.call g.calls.first (g.body.site 4) (fun s => (s.set 9 (reg k)).set 10 (reg (Runs.flag b))) ran rfl
    (by exact Nat.le_refl 5) (restore_pair (by simp) (by simp) rfl) ?_
  refine At.write (g.body.site 5) 2 k.toUInt64 rfl ?_
  refine At.clear (g.body.site 6) 9 rfl ?_
  refine At.write (g.body.site 7) 5 (Runs.flag b).toUInt64 rfl ?_
  refine At.clear (g.body.site 8) 10 rfl ?_
  exact scanSecond g dir first

end ViveProofs.Libraries.Resident.Cached.WordPlanner
