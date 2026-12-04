-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Merge.Write

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

namespace Merge

open KeySort (Rows)
open Stable (Indices Pair Run Progress)
open Stable.NaturalRun (position Chain)
open Radix (words IsWord)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post} {orig t : Indices} {i j k : Nat}
  (g : Layout p q) (d : Data) (size : orig.size = d.n) (more : Next d p pol q orig m (k+1) P)
  (same : orig.Same t) (state : d.valid t i j k)

include g size more same state
variable (active : k < d.n)
include active

private theorem choose (s : Bank) : PC p pol q 20 m (d.atBoth t i j k s) P := by
  have ih := state.i_high
  have jl := state.j_low
  have jh := state.j_high
  have sum := state.cursor
  have lim : d.n < UInt64.size := d.fit
  have mid : d.mid < d.n := d.high
  refine testEq (g.body.site 20) rfl rfl (show i < UInt64.size by omega) (show d.mid < UInt64.size by omega) ?_ ?_
  · intro eq
    have right : j < d.n := by omega
    unfold Data.atBoth
    rw [d.rpos_ok jl right]
    exact At.rebase (takeRight g d size more same state right (by omega)) rfl
  · intro no
    have left : i < d.mid := by omega
    refine testEq (g.body.site 21) rfl rfl (show j-d.mid < UInt64.size by omega)
      (show d.n-d.mid < UInt64.size by omega) ?_ ?_
    · intro hit
      unfold Data.atBoth Data.loc
      rw [d.lpos_ok left]
      exact At.rebase (takeLeft g d size more same state left (by omega)) rfl
    · intro keep
      have right : j < d.n := by omega
      unfold Data.atBoth Data.loc
      rw [d.lpos_ok left,d.rpos_ok jl right]
      exact select g d size more same state left right s

private theorem whereRight (s : Bank) : PC p pol q 16 m (d.loc t i j k s) P := by
  have jl := state.j_low
  by_cases reverse_ : d.r = true
  · have neq : (Runs.flag d.r).toUInt64 ≠ 0 := by simp [Runs.flag,reverse_]
    have value : (d.n-1).toUInt64 - (j-d.mid).toUInt64 = d.rpos j := by simp [Data.rpos,reverse_]
    refine At.zero (g.body.site 16) _ rfl (fun eq => (neq eq).elim) (fun _ => ?_)
    refine At.compute (g.body.site 19) 15 value rfl ?_
    exact choose g d size more same state active s
  · have eq : (Runs.flag d.r).toUInt64 = 0 := by simp [Runs.flag,reverse_]
    have value : d.mid.toUInt64 + (j-d.mid).toUInt64 = d.rpos j := by rw [add,show d.mid+(j-d.mid)=j by omega]; simp [Data.rpos,reverse_]
    refine At.zero (g.body.site 16) _ rfl (fun _ => ?_) (fun ne => (ne eq).elim)
    refine At.compute (g.body.site 17) 15 value rfl (At.jump (g.body.site 18) ?_)
    exact choose g d size more same state active s

theorem whereLeft (s : Bank) : PC p pol q 12 m (d.state t i j k s) P := by
  by_cases reverse_ : d.l = true
  · have neq : (Runs.flag d.l).toUInt64 ≠ 0 := by simp [Runs.flag,reverse_]
    have value : (d.mid-1).toUInt64 - i.toUInt64 = d.lpos i := by simp [Data.lpos,reverse_]
    refine At.zero (g.body.site 12) _ rfl (fun eq => (neq eq).elim) (fun _ => ?_)
    refine At.compute (g.body.site 15) 14 value rfl ?_
    exact whereRight g d size more same state active s
  · have eq : (Runs.flag d.l).toUInt64 = 0 := by simp [Runs.flag,reverse_]
    have value : i.toUInt64 = d.lpos i := by simp [Data.lpos,reverse_]
    refine At.zero (g.body.site 12) _ rfl (fun _ => ?_) (fun ne => (ne eq).elim)
    refine At.compute (g.body.site 13) 14 value rfl (At.jump (g.body.site 14) ?_)
    exact whereRight g d size more same state active s

end Merge

end ViveProofs.Libraries.Resident.Cached.WordPlanner
