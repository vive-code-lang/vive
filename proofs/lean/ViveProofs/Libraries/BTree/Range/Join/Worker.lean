-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Join.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Join

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Paths}
  (w : Layout p q v.projection) (bounds : x.hi ≤ v.n) (first_ : x.lo < v.n) (last : 0 < x.hi)

include w bounds first_ last

private theorem check_ (cmp : Rank v.order (v.key x.lo) (v.key (x.hi-1)) c) (u : Bank) :
    PC p pol q m v x s 15 ((bank v x s u).put 10 c) := by
  have back : x.hi-1 < v.n := by omega
  refine At.eq (w.body.site 15) c rfl ?_ ?_
  · intro gt
    have no : ¬x.live := by
      intro low
      have cmp_ := v.sorted (i:=x.lo) (by change x.lo < x.hi at low; omega) back
      exact cmp.left.mpr cmp_ gt
    exact At.rebase (empty_ w no) rfl
  · intro le
    have lo : x.live := by
      have ok := cmp.left.mp le
      by_cases lt : x.lo < x.hi
      · exact lt
      · exact ((v.ordered (x.hi-1) x.lo (by omega) first_).2 ok).elim
    exact At.rebase (full w bounds lo) rfl

private theorem compare (u : Bank) : PC p pol q m v x s 3 (bank v x s u) := by
  have back : x.hi-1 < v.n := by omega
  have l : left v x = v.slot x.lo+1 := by simp [left,handleAt,visit,first_,handle]
  have r : right v x = v.slot (x.hi-1)+1 := by simp [right,handleAt,visit,show x.hi≠0 by omega,handle]
  obtain ⟨_,code,run_,order⟩ := w.rank pol m _ _ (v.valid _ first_) (v.valid _ back)
  refine At.borrow (w.body.site 3) v.entries rfl ?_
  refine At.compute (w.body.site 4) 12 (show (left v x).toUInt64 - 1 = (v.slot x.lo).toUInt64 by rw [l]; exact dec _) rfl ?_
  refine v.toStore.borrow (w.body.site 5) first_ (.inl rfl) rfl ?_
  refine At.compute (w.body.site 6) 12 (show (right v x).toUInt64 - 1 = (v.slot (x.hi-1)).toUInt64 by rw [r]; exact dec _) rfl ?_
  refine v.toStore.borrow (w.body.site 7) back (.inl rfl) rfl ?_
  refine At.borrow (w.body.site 8) (v.key x.lo) rfl ?_
  refine At.borrow (w.body.site 9) (v.key (x.hi-1)) rfl ?_
  refine At.write (w.body.site 10) 10 1 rfl ?_
  refine At.call w.cmp (w.body.site 11) (·.put 10 code) run_ rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  let after_ := (((((((bank v x s u).set 11 (ref v.entries)).set 6 (ref (v.pair x.lo))).set 7 (ref (v.pair (x.hi-1)))).set 8 none).set 9 none).put 10 code).set 12 (reg (v.slot (x.hi-1)))
  refine At.advance (w.body.site 30) (t:=after_) (after:=m) (ok:=true) rfl (At.jump (w.body.site 31) ?_)
  refine Resident.dropRef (w.body.site 12) (v.pair (x.hi-1)) rfl ?_
  refine Resident.dropRef (w.body.site 13) (v.pair x.lo) rfl (At.jump (w.body.site 14) ?_)
  refine At.clear (w.body.site 32) 11 rfl (At.jump (w.body.site 33) ?_)
  exact At.rebase (check_ w bounds first_ last order) rfl

omit first_ last in
private theorem decide_ (start : x.lo ≤ v.n) (u : Bank) : PC p pol q m v x s 0 (bank v x s u) := by
  have a := handle_ok (r:=0) start
  have b := handle_ok (r:=1) bounds
  refine testZero (w.body.site 0) a rfl ?_ ?_
  · intro zero_
    have no : ¬x.live := by
      intro live_
      have low := Nat.lt_of_lt_of_le live_ bounds
      simp [handleAt,visit,low,handle] at zero_
    exact empty_ w no u
  · intro left_
    refine testZero (w.body.site 1) b rfl ?_ ?_
    · intro zero_
      have no : ¬x.live := by
        intro live_
        have nz : x.hi ≠ 0 := by change x.lo < x.hi at live_; omega
        simp [handleAt,visit,nz,handle] at zero_
      exact empty_ w no u
    · intro right_
      have front_ : x.lo < v.n := by
        by_cases lt : x.lo < v.n
        · exact lt
        · simp [handleAt,visit,lt] at left_
      have last_ : x.hi ≠ 0 := by
        intro eq
        simp [handleAt,visit,eq] at right_
      refine Resident.testEq (w.body.site 2) rfl rfl a b ?_ ?_
      · intro same
        simp [handleAt,visit,front_,last_,handle] at same
        have eq := v.unique _ _ front_ (show x.hi-1 < v.n by omega) same
        exact full w bounds (by unfold Interval.live; omega) u
      · intro _
        exact compare w bounds front_ (Nat.pos_of_ne_zero last_) u

omit bounds first_ last in
theorem worker (start : x.lo ≤ v.n) (stop : x.hi ≤ v.n) (s : Paths) :
    ∃ cost, Returns p pol cost (Machine.frame q (input v x s)) m true (output v x s) m := by
  apply StructuralKeys.Owned.returns
  let u := bank v x s Bank.empty
  refine Produces.start w.body (decide_ (s:=s) w stop start Bank.empty) ?_
  apply initialSlots (n:=6) (input v x s) u rfl _ 9
  intro i le
  simp [u,bank,Bank.set,Bank.empty,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,show 3≠i by omega,show 4≠i by omega]

end Join

end Range

end ViveProofs.Libraries.BTree
