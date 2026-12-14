-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Both.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Both.Join

abbrev left (v : Arena) (x : Interval) := handleAt v 0 x.lo
abbrev right (v : Arena) (x : Interval) := handleAt v 1 x.hi

def frame (lo hi : Mark v) (s : Paths) (first last : Nat) (u : Bank) :=
  ((((base lo hi u).set 8 (some s.front.value)).set 9 (reg first)).set 10 (some s.back.value)).set 11 (reg last)

abbrev bank (lo hi : Mark v) (x : Interval) (s : Paths) := frame lo hi s (left v x) (right v x)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {P : Post} {v : Arena}
  {lo hi : Mark v} {x : Interval} {s : Paths} (w : Layout p q v.projection)
  (yes : P true (args lo hi x (some s)) m)

include w yes

private theorem pack (u : Bank) :
    At p pol q 21 30 m (frame lo hi s (ticket v x false) (ticket v x true) u) P := by
  let t := (((((base lo hi u).set 8 none).set 9 none).set 10 none).set 11 none).set 5 (some (image v x s))
  refine At.advance (w.body.site 30) (ok:=true) (t:=t) (after:=m) rfl ?_
  exact At.finish (w.body.site 31) (args lo hi x (some s)) rfl yes

private theorem empty_ (empty : ¬x.live) (u : Bank) : At p pol q 21 14 m (bank lo hi x s u) P := by
  have z d : (0 : UInt64) = (ticket v x d).toUInt64 := by simp [ticket,Interval.pick,empty]
  refine At.compute (w.body.site 14) 11 (z true) rfl ?_
  refine At.compute (w.body.site 15) 9 (z false) rfl ?_
  exact At.jump (w.body.site 16) (At.rebase (pack w yes) rfl)

private theorem full (upper : x.hi ≤ v.n) (nonempty : x.live) (u : Bank) : At p pol q 21 30 m (bank lo hi x s u) P := by
  have l : left v x = ticket v x false := held upper nonempty false
  have r : right v x = ticket v x true := held upper nonempty true
  unfold bank
  rw [l,r]
  exact pack w yes u

variable (bounds : x.hi ≤ v.n) (first_ : x.lo < v.n) (last : 0 < x.hi)

include bounds first_ last

private theorem check_ (cmp : Rank v.order (v.key x.lo) (v.key (x.hi-1)) c) (u : Bank) :
    At p pol q 21 27 m ((bank lo hi x s u).put 6 c) P := by
  have back : x.hi-1 < v.n := by omega
  refine At.eq (w.body.site 27) c rfl ?_ ?_
  · intro gt
    have no : ¬x.live := by
      intro low
      have cmp_ := v.sorted (i:=x.lo) (by change x.lo < x.hi at low; omega) back
      exact cmp.left.mpr cmp_ gt
    have z d : (0 : UInt64) = (ticket v x d).toUInt64 := by simp [ticket,Interval.pick,no]
    refine At.compute (w.body.site 28) 11 (z true) rfl ?_
    refine At.compute (w.body.site 29) 9 (z false) rfl ?_
    exact At.rebase (pack w yes) rfl
  · intro le
    have lo : x.live := by
      have ok := cmp.left.mp le
      by_cases lt : x.lo < x.hi
      · exact lt
      · exact ((v.ordered (x.hi-1) x.lo (by omega) first_).2 ok).elim
    exact At.rebase (full w yes bounds lo) rfl

private theorem compare (u : Bank) : At p pol q 21 18 m (bank lo hi x s u) P := by
  have back : x.hi-1 < v.n := by omega
  have l : left v x = v.slot x.lo+1 := by simp [left,handleAt,visit,first_,handle]
  have r : right v x = v.slot (x.hi-1)+1 := by simp [right,handleAt,visit,show x.hi≠0 by omega,handle]
  obtain ⟨_,code,run_,order⟩ := w.rank pol m _ _ (v.valid _ first_) (v.valid _ back)
  refine At.borrow (w.body.site 18) v.entries rfl ?_
  refine At.bin (w.body.site 19) (show (left v x).toUInt64 - 1 = (v.slot x.lo).toUInt64 by rw [l]; exact dec _) rfl ?_
  refine v.toStore.borrow (w.body.site 20) first_ (.inl rfl) rfl ?_
  refine At.borrow (w.body.site 21) (v.key x.lo) rfl ?_
  refine At.bin (w.body.site 22) (show (right v x).toUInt64 - 1 = (v.slot (x.hi-1)).toUInt64 by rw [r]; exact dec _) rfl ?_
  refine v.toStore.borrow (w.body.site 23) back (.inl rfl) rfl ?_
  refine At.borrow (w.body.site 24) (v.key (x.hi-1)) rfl ?_
  refine At.set (w.body.site 25) 1 rfl ?_
  refine At.call w.cmp (w.body.site 26) (·.put 6 code) run_ rfl (restore_set rfl) ?_
  let slots := ((bank lo hi x s u).set 13 (reg (v.slot x.lo))).set 16 (reg (v.slot (x.hi-1)))
  let after_ := (((((slots.put 6 code).set 12 none).set 14 none).set 15 none).set 17 none).set 18 none
  refine At.advance (w.body.site 38) (t:=after_) (after:=m) (ok:=true) rfl ?_
  exact At.rebase (check_ w yes bounds first_ last order) rfl

omit first_ last in
theorem assemble (start : x.lo ≤ v.n) (u : Bank) : At p pol q 21 12 m (bank lo hi x s u) P := by
  have a := handle_ok (r:=0) start
  have b := handle_ok (r:=1) bounds
  refine testZero (w.body.site 12) a rfl ?_ ?_
  · intro zero_
    have no : ¬x.live := by
      intro live_
      have low := Nat.lt_of_lt_of_le live_ bounds
      simp [handleAt,visit,low,handle] at zero_
    exact empty_ w yes no u
  · intro left_
    refine testZero (w.body.site 13) b rfl ?_ ?_
    · intro zero_
      have no : ¬x.live := by
        intro live_
        have nz : x.hi ≠ 0 := by change x.lo < x.hi at live_; omega
        simp [handleAt,visit,nz,handle] at zero_
      exact empty_ w yes no u
    · intro right_
      have front_ : x.lo < v.n := by
        by_cases lt : x.lo < v.n
        · exact lt
        · simp [handleAt,visit,lt] at left_
      have last_ : x.hi ≠ 0 := by
        intro eq
        simp [handleAt,visit,eq] at right_
      refine Resident.testEq (w.body.site 17) rfl rfl a b ?_ ?_
      · intro same
        simp [handleAt,visit,front_,last_,handle] at same
        have eq := v.unique _ _ front_ (show x.hi-1 < v.n by omega) same
        exact full w yes bounds (by unfold Interval.live; omega) u
      · intro _
        exact compare w yes bounds front_ (Nat.pos_of_ne_zero last_) u

end Both.Join

end Range

end ViveProofs.Libraries.BTree
