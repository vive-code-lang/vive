-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch
open Stable (edge)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows}
  {width k : Nat} (g : Layout p q v.plan) (grants : Grants pol m v.n) (small : width ≤ v.n)

def cut (v : Rows) (src dst : Indices) (width k : Nat) (s : Bank) :=
  ((state v src dst width k s).set 9 (reg (edge k width v.n))).set 10 (reg (edge k (width+width) v.n))

variable (active : k < v.n) (next : Sweep p pol q v m width (edge k (width+width) v.n))
  {src dst : Indices} (buffers : pair m v.n src dst) (runs : Runs v.positions src.map v.n width k)
  (written : Written v (width+width) k dst)

include active next buffers runs written g in
private theorem combine (s : Bank) : Active p pol q v m 18 (cut v src dst width k s) := by
  let hi := edge k (width+width) v.n
  obtain ⟨u,t⟩ := buffers.size (n := v.n) (by simp) (by simp)
  obtain ⟨runs_,rest⟩ := runs.pair (Nat.le_of_lt active)
  obtain ⟨_,ys,ran,change,sorted⟩ := Merge.worker (pol := pol) (v := v) (m := acquired m v.n) (dst := dst) g.work
    ⟨Stable.Edge.upper,Nat.le_trans Stable.Edge.upper u,runs_⟩ (Nat.le_trans Stable.Edge.upper t)
  have updated := buffers.change (.refl src) change.toSame
  refine At.call g.merge (g.body.site 18) (·.set 2 ys.slot) ran rfl (by exact Nat.le_refl 6) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 19) 7 hi.toUInt64 rfl (At.jump (g.body.site 20) ?_)
  exact At.rebase (next src ys updated rest (written.extend active change sorted)) rfl

private theorem offset {pos n width : Nat} (low : pos ≤ n) : pos.toUInt64 + (min width (n-pos)).toUInt64 = (edge pos width n).toUInt64 :=
  (add ..).trans (congrArg Nat.toUInt64 (Stable.Edge.offset low))

include active next buffers runs written g small in
theorem compute (s : Bank) : Active p pol q v m 12 (state v src dst width k s) := by
  have le := Nat.le_of_lt active
  have bound : v.n < UInt64.size := v.sized
  have fit := Nat.lt_of_le_of_lt small bound
  let mid := edge k width v.n
  have middle : mid ≤ v.n := Stable.Edge.upper
  refine At.compute (g.body.site 12) 8 (word_sub le) rfl ?_
  refine selectMin (g.body.site 13) fit (right := v.n-k) (by omega) rfl rfl ?_
  refine At.compute (g.body.site 14) 9 (offset (width := width) le) rfl ?_
  refine At.compute (g.body.site 15) 8 (word_sub middle) rfl ?_
  refine selectMin (g.body.site 16) fit (right := v.n-mid) (by omega) rfl rfl ?_
  have last : mid.toUInt64 + (min width (v.n-mid)).toUInt64 = (edge k (width+width) v.n).toUInt64 :=
    (offset middle).trans (congrArg Nat.toUInt64 Stable.Edge.twice)
  refine At.compute (g.body.site 17) 10 last rfl ?_
  exact At.rebase (combine g active next buffers runs written) rfl

end Planning

end ViveProofs.Libraries.Resident.KeySort
