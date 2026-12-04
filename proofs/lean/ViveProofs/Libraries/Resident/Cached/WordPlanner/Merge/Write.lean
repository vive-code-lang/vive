-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Merge.Code

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

namespace Merge

open KeySort (Rows)
open Stable (Indices Pair Run Progress)
open Stable.NaturalRun (position Chain)
open Radix (words IsWord)

def Data.atLeft (d : Data) (t : Indices) (i j k : Nat) (s : Bank) := (d.state t i j k s).set 14 (reg (d.ix i))
def Data.atRight (d : Data) (t : Indices) (i j k : Nat) (s : Bank) := (d.state t i j k s).set 15 (reg (d.ix j))

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post} {orig t : Indices} {i j k : Nat}
  (g : Layout p q) (d : Data) (size : orig.size = d.n) (more : Next d p pol q orig m (k+1) P)
  (same : orig.Same t) (state : d.valid t i j k)

include g size more same state

theorem takeLeft (left : i < d.mid) (pick : j < d.n → d.v.positions.le (d.ix i) (d.ix j)) (s : Bank) :
    PC p pol q 33 m (d.atLeft t i j k s) P := by
  have hit := state.room (.inl left)
  have low : k < t.size := by rw [same.size,size]; exact hit
  let out := t.write k (d.ix i)
  have fit : d.ix i < UInt64.size := Nat.lt_trans (Nat.lt_trans (d.left_pos left) d.high) d.fit
  have placed : d.valid out (i+1) j (k+1) :=
    Progress.left d.pair state left pick (t.at_write low fit) (fun _ h => t.kept (by omega))
  refine Indices.store (g.body.site 33) t (j:=d.ix i) rfl rfl rfl low (Nat.lt_trans hit d.fit) ?_
  refine At.compute (g.body.site 34) 8 (inc i) rfl ?_
  refine At.compute (g.body.site 35) 10 (inc k) rfl (At.jump (g.body.site 36) ?_)
  exact At.rebase (more out (same.trans ⟨rfl,Indices.size_write⟩) _ _ placed) rfl

theorem takeRight (right : j < d.n) (pick : i < d.mid → d.v.positions.le (d.ix j) (d.ix i)) (s : Bank) :
    PC p pol q 30 m (d.atRight t i j k s) P := by
  have hit := state.room (.inr right)
  have low : k < t.size := by rw [same.size,size]; exact hit
  let out := t.write k (d.ix j)
  have start := state.j_low
  have fit : d.ix j < UInt64.size := Nat.lt_trans (d.right_pos start right).2 d.fit
  have placed : d.valid out i (j+1) (k+1) :=
    Progress.right d.pair state right pick (t.at_write low fit) (fun _ h => t.kept (by omega))
  have next_ : (j-d.mid).toUInt64 + 1 = (j+1-d.mid).toUInt64 := by rw [inc,show j-d.mid+1 = j+1-d.mid by omega]
  refine Indices.store (g.body.site 30) t (j:=d.ix j) rfl rfl rfl low (Nat.lt_trans hit d.fit) ?_
  refine At.compute (g.body.site 31) 9 next_ rfl (At.jump (g.body.site 32) ?_)
  refine At.compute (g.body.site 35) 10 (inc k) rfl (At.jump (g.body.site 36) ?_)
  exact At.rebase (more out (same.trans ⟨rfl,Indices.size_write⟩) _ _ placed) rfl

theorem select (left : i < d.mid) (right : j < d.n) (s : Bank) : PC p pol q 22 m (d.ready t i j k s) P := by
  have a := d.left_pos left
  have ⟨b,c⟩ := d.right_pos state.j_low right
  let x := words d.v (d.ix i)
  let y := words d.v (d.ix j)
  refine g.keyAt.call d.key (g.body.site 22) (init:=s 6) (Nat.lt_trans a d.high) rfl rfl ?_
  refine g.keyAt.call d.key (g.body.site 23) (init:=s 7) c rfl rfl ?_
  refine Runs.compare d.key (i:=d.ix i) (k:=d.ix j) (g.body.site 24) rfl rfl ?_ ?_
  · intro le
    have pick : d.v.positions.le (d.ix i) (d.ix j) := ⟨le,by omega⟩
    refine At.drop (g.body.site 25) x rfl rfl ?_
    refine At.drop (g.body.site 26) y rfl rfl (At.jump (g.body.site 27) ?_)
    exact At.rebase (takeLeft g d size more same state left (fun _ => pick)) rfl
  · intro le no
    have pick : d.v.positions.le (d.ix j) (d.ix i) := ⟨le,fun yes => (no yes).elim⟩
    refine At.drop (g.body.site 28) x rfl rfl ?_
    refine At.drop (g.body.site 29) y rfl rfl ?_
    exact At.rebase (takeRight g d size more same state right (fun _ => pick)) rfl

end Merge

end ViveProofs.Libraries.Resident.Cached.WordPlanner
