-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Merge.Step

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

namespace Merge

open KeySort (Rows)
open Stable (Indices Pair Run Progress)
open Stable.NaturalRun (position Chain)
open Radix (words IsWord)

open Stable.Scratch

inductive Result (d : Data) (pol : RunPolicy) (m : Memory) : Option Indices → Memory → Prop where
  | no (refuse : ¬permits pol m d.n) : Result d pol m none (deny m)
  | yes (allow_ : permits pol m d.n) (same : (fresh m d.n).Same t) (order : Run d.v.positions t.map 0 d.n) :
      Result d pol m t (grant m d.n)

def answer (d : Data) (pol : RunPolicy) (m : Memory) : Post := fun ok fields after =>
  ∃ t, ok = t.isSome ∧ fields = d.params t ∧ Result d pol m t after

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (d : Data) (ok : permits pol m d.n)

include g ok

private theorem loop (k : Nat) (end_ : k ≤ d.n) :
    Next d p pol q (fresh m d.n) (grant m d.n) k (answer d pol m) := by
  intro t same i j cur s
  refine At.lt (g.body.site 11) (Nat.lt_of_le_of_lt end_ d.fit) d.fit rfl rfl ?_ ?_
  · intro more
    change k < d.n at more
    exact whereLeft g d size_fresh (loop (k+1) more) same cur more s
  · intro no
    change ¬k < d.n at no
    have bounds := cur.j_high
    have left := cur.i_high
    have sum := cur.cursor
    exact At.finish (g.body.site 37) (d.params t) rfl ⟨some t,rfl,rfl,.yes ok same (cur.done (by omega))⟩
termination_by d.n-k
decreasing_by change d.n-(k+1) < d.n-k; omega

private theorem start (s : Bank) : PC p pol q 5 (grant m d.n) (d.slots (fresh m d.n) s) (answer d pol m) := by
  have low := d.low
  have high : d.mid < d.n := d.high
  refine At.write (g.body.site 5) 8 0 rfl ?_
  refine At.compute (g.body.site 6) 9 (show (0 : UInt64) = (d.mid-d.mid).toUInt64 by simp) rfl ?_
  refine At.write (g.body.site 7) 10 0 rfl ?_
  refine At.compute (g.body.site 8) 11 (sub_ (i:=d.mid) low) rfl ?_
  refine At.compute (g.body.site 9) 12 (sub_ (j:=1) (i:=d.n) (by omega)) rfl ?_
  refine At.compute (g.body.site 10) 13 (sub_ (Nat.le_of_lt high)) rfl ?_
  exact At.rebase (loop g d ok 0 (Nat.zero_le _) _ (.refl _) _ _ (Progress.initial d.pair)) rfl

omit g ok in
private theorem inputs : d.params none ++ Array.replicate 14 none = packed 20 (d.slots none Bank.empty) := by
  apply Array.ext
  · simp [Data.params,args]
  intro i hi hj
  rw [Keys.packed_index]
  by_cases low : i < 6
  · rw [Array.getElem_append_left (show i < (d.params none).size from low)]
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [Array.getElem_append_right (show (d.params none).size ≤ i from Nat.le_of_not_gt low)]
    simp [Data.slots,Bank.set,Bank.empty,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,
      show 3≠i by omega,show 4≠i by omega,show 5≠i by omega]

omit ok in
theorem worker : ∃ fuel t after, Returns p pol fuel (Machine.frame q (d.params none)) m t.isSome (d.params t) after ∧
    Result d pol m t after := by
  have ran : Produces p pol (Machine.frame q (d.params none)) m (answer d pol m) := by
    refine Produces.start g.body ?_ (inputs d)
    refine At.write (g.body.site 0) 16 d.mid.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 17 d.n.toUInt64 rfl ?_
    refine At.write (g.body.site 2) 18 (Runs.flag d.l).toUInt64 rfl ?_
    refine At.write (g.body.site 3) 19 (Runs.flag d.r).toUInt64 rfl ?_
    refine allocate (g.body.site 4) rfl (Nat.lt_trans d.low d.high) d.fit ?_ ?_
    · intro yes; exact At.rebase (start g d yes) rfl
    · intro no; exact At.finish (g.body.site 39) (d.params none) rfl ⟨none,rfl,rfl,.no no⟩
  obtain ⟨fuel,_,_,after,run_,t,rfl,rfl,post⟩ := ran
  exact ⟨fuel,t,after,run_,post⟩

end Merge

end ViveProofs.Libraries.Resident.Cached.WordPlanner
