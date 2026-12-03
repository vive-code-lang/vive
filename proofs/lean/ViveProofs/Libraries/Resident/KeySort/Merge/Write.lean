-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Merge.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Merge

open Stable (Indices Pair Progress Run)

variable {p : Checked} {q : CheckedProc} {v : Rows} {src dst : Indices}
  {lo mid hi i j k : Nat} {pol : RunPolicy} {m : Memory}
  (g : Layout p q v.plan) (h : Valid v src lo mid hi) (fits : hi ≤ dst.size)
  (here : Gathering v src dst lo mid hi i j k) (more : More v src p pol q m lo mid hi (k+1))

include g h fits here more

theorem left (active : i < mid) (pick : j < hi → v.positions.le (src.map i) (src.map j)) (s : Bank) :
    PC p pol q 11 m ((state v src dst lo mid hi i j k s).set 10 (reg (src.map i))) (result v src dst lo mid hi m) := by
  have inside := here.room (.inl active)
  have low := Nat.lt_of_lt_of_le inside fits
  have fit := Nat.lt_trans inside h.sized
  let out := dst.write k (src.map i)
  have size : hi ≤ out.size := by simpa [out] using fits
  have next : Gathering v src out lo mid hi (i+1) j (k+1) :=
    Progress.left h.pair here active pick (dst.at_write low (src.sized i)) (fun _ p => dst.kept (by omega))
  refine Indices.store (g.body.site 11) dst (j := src.map i) rfl rfl rfl low fit ?_
  refine At.compute (g.body.site 12) 8 (inc k) rfl ?_
  refine At.compute (g.body.site 13) 6 (inc i) rfl (At.jump (g.body.site 14) ?_)
  have changed : Indices.Changed lo hi dst out := .write ⟨here.output.1,inside⟩
  exact prior (At.rebase (more (i+1) j out size next) rfl) changed

theorem right (active : j < hi) (pick : i < mid → v.positions.le (src.map j) (src.map i)) (s : Bank) :
    PC p pol q 17 m ((state v src dst lo mid hi i j k s).set 11 (reg (src.map j))) (result v src dst lo mid hi m) := by
  have inside := here.room (.inr active)
  have low := Nat.lt_of_lt_of_le inside fits
  have fit := Nat.lt_trans inside h.sized
  let out := dst.write k (src.map j)
  have size : hi ≤ out.size := by simpa [out] using fits
  have next : Gathering v src out lo mid hi i (j+1) (k+1) :=
    Progress.right h.pair here active pick (dst.at_write low (src.sized j)) (fun _ p => dst.kept (by omega))
  refine Indices.store (g.body.site 17) dst (j := src.map j) rfl rfl rfl low fit ?_
  refine At.compute (g.body.site 18) 8 (inc k) rfl ?_
  refine At.compute (g.body.site 19) 7 (inc j) rfl (At.jump (g.body.site 20) ?_)
  have changed : Indices.Changed lo hi dst out := .write ⟨here.output.1,inside⟩
  exact prior (At.rebase (more i (j+1) out size next) rfl) changed

end Merge

end ViveProofs.Libraries.Resident.KeySort
