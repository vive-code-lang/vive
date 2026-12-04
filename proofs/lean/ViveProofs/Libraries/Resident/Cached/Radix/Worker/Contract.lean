-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Seed

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

open Stable.Scratch

/-- The extra 256 entries are the histogram. The two n-element index
    regions alternate as input and output at each varying digit. -/
inductive Result (v : Rows) (pol : RunPolicy) (m : Memory) : Option Indices → Memory → Prop where
  | oversize (tooWide : ¬supported v.n) : Result v pol m none m
  | unavailable (width : supported v.n) (refused : ¬permits pol m (space v.n)) : Result v pol m none (deny m)
  | plan (width : supported v.n) (granted : permits pol m (space v.n)) (same : (fresh m (space v.n)).Same t)
      (sorted : Stable.Run v.positions t.map 0 v.n) : Result v pol m t (grant m (space v.n))

def answer (v : Rows) (pol : RunPolicy) (m : Memory) : Post := fun ok slots after =>
  ∃ out, ok = out.isSome ∧ slots = args v out ∧ Result v pol m out after

private theorem inputs (v : Rows) : args v none ++ Array.replicate 20 none = packed 22 (Bank.empty.set 0 v.slot) := by
  apply Array.ext
  · simp [args]
  intro i hi hj
  rw [Keys.packed_index]
  by_cases low : i < 2
  · rw [Array.getElem_append_left (show i < (args v none).size from low)]
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> rfl
  · rw [Array.getElem_append_right (show (args v none).size ≤ i from Nat.le_of_not_gt low)]
    simp [Bank.set,Bank.empty,show 0 ≠ i by omega]

theorem worker {v : Rows} (g : Layout p q) (key : IsWord v) (nonempty : 0 < v.n) :
    ∃ fuel out after, Returns p pol fuel (Machine.frame q (args v none)) m out.isSome (args v out) after ∧
      Result v pol m out after := by
  have proof : Produces p pol (Machine.frame q (args v none)) m (answer v pol m) := by
    refine Produces.start g.body (n:=22) (s:=Bank.empty.set 0 v.slot) ?_ (inputs v)
    refine At.write (g.body.site 0) 21 0 rfl ?_
    refine At.write (g.body.site 1) 4 v.n.toUInt64 rfl ?_
    refine testLE (g.body.site 2) v.limit (show 9223372036854775679 < UInt64.size by decide) rfl rfl ?_ ?_
    · intro fits
      refine At.compute (g.body.site 3) 5 (add v.n v.n) rfl ?_
      refine At.compute (g.body.site 4) 6 (add (v.n+v.n) 256) rfl ?_
      refine g.keyAt.call key (g.body.site 5) (init:=none) nonempty rfl rfl ?_
      refine At.write (g.body.site 6) 7 (words v 0) rfl ?_
      refine At.clear (g.body.site 7) 8 rfl ?_
      refine allocate (g.body.site 8) rfl (show 0 < space v.n by unfold space; omega) (space_fits.1 fits) ?_ ?_
      · intro granted
        have accept : Accepts v (fresh m (space v.n)) (grant m (space v.n)) (answer v pol m) :=
          fun t same order => ⟨some t,rfl,rfl,.plan fits granted same order⟩
        exact At.rebase (setup g key fits accept size_fresh) rfl
      · intro refused
        exact At.finish (g.body.site 82) (args v none) rfl ⟨none,rfl,rfl,.unavailable fits refused⟩
    · intro big
      exact At.finish (g.body.site 82) (args v none) rfl ⟨none,rfl,rfl,.oversize (Nat.not_le.mpr big)⟩
  obtain ⟨fuel,_,_,after,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨fuel,out,after,run_,post⟩

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
