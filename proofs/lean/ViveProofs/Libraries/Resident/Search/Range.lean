-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Search.Medians

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Search

variable {w : Window} (g : Layout p) (accepts : g.engine.Accepts w) {c : Request}

include accepts in
private theorem small (live : w.Valid xs) (in_ : Within lo hi c.rank) (limit : hi ≤ w.n) (b : Bank) :
    PC g pol 31 m (state w xs c lo hi budget b) (post w xs c lo hi m) := by
  have nonempty := Nat.lt_of_le_of_lt in_.1 in_.2
  obtain ⟨_,ok,ys,ran,valid,deny,done⟩ := Insertion.sorts g.engine accepts nonempty limit live
  refine At.call g.engine.insertion (g.body.site 31)
    (fun s => (s.set 0 (w.root ys)).set 11 (if ok then word 1 else none))
    ran rfl (by exact Nat.le_refl 8) (restore_pair (by simp) (by simp) rfl) ?_
  cases ok with
  | true => exact At.finish (g.body.site 32) (args w ys c) rfl ⟨ys,rfl,rfl,valid,deny,.sorted in_ done⟩
  | false => exact refused g valid (deny rfl) done.edits rfl

include accepts in
private theorem iteration (live : w.Valid xs) (in_ : Within lo hi c.rank) (limit : hi ≤ w.n)
    (fits : budget < UInt64.size) (more : Smaller g pol w m (hi-lo)) : Loop g pol w m c lo hi budget xs := by
  intro b
  have size := w.sized
  have width : hi-lo < UInt64.size := by omega
  have nonempty := Nat.le_trans in_.1 (Nat.le_of_lt in_.2)
  obtain ⟨_,leaf⟩ := Credit.threshold (pol := pol) (m := m) g.engine.tuning width
  refine At.compute (g.body.site 9) 16 (Library.word_sub nonempty) rfl ?_
  refine At.call g.engine.tuning.leaf (g.body.site 10) id leaf rfl (by exact Nat.le_refl 1) (restore_keep rfl) ?_
  by_cases small_ : hi-lo ≤ 16
  · simp only [small_,decide_true,↓reduceIte,id]
    exact At.rebase (small (budget := budget) g accepts live in_ limit) rfl
  simp only [small_,decide_false,Bool.false_eq_true,↓reduceIte,id]
  refine testLE (g.body.site 11) width fits rfl rfl ?_ ?_
  · intro available
    refine At.compute (g.body.site 12) 14 (Library.word_sub available) rfl ?_
    exact At.rebase (quick (budget := budget-(hi-lo)) more live in_ limit (by omega) accepts) rfl
  · intro _
    refine At.write (g.body.site 15) 14 0 rfl ?_
    exact At.rebase (fallback accepts more live in_ limit (by omega)) rfl

include accepts in
private theorem loop (c : Request) (lo hi budget : Nat) (xs : Storage)
    (live : w.Valid xs) (inside : Within lo hi c.rank) (limit : hi ≤ w.n) (fits : budget < UInt64.size) :
    Loop g pol w m c lo hi budget xs := by
  refine iteration g accepts live inside limit fits ?_
  intro next i j n ys valid rank bound allowance smaller
  exact loop next i j n ys valid rank bound allowance
termination_by hi-lo

include accepts in
/-- Each candidate region strictly shrinks, including the recursive
    search for a pivot among the gathered medians. -/
theorem run (live : w.Valid xs) (inside : Within c.lo c.hi c.rank) (limit : c.hi ≤ w.n) (fits : c.credit < UInt64.size) :
    Produces p pol (Machine.frame g.search.proc (args w xs c)) m (post w xs c c.lo c.hi m) :=
  invoke g (loop g accepts c c.lo c.hi c.credit xs live inside limit fits)

end Search

end ViveProofs.Libraries.Resident
