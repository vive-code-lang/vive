-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Merge

variable {p : Checked} {q : CheckedProc} {w : Window} {src dst : Indices}
  {lo mid hi i j k : Nat} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (h : Valid w src lo mid hi) (fits : hi ≤ dst.size)
  (here : Gathering w src dst lo mid hi i j k) (more : More w src p pol q m lo mid hi (k+1))

include g h fits here more

theorem left (active : i < mid) (pick : j < hi → (ordering w).le (src.map i) (src.map j)) (s : Bank) :
    PC p pol q 17 m ((state w src dst lo mid hi i j k s).set 11 (reg (src.map i))) (result w src dst lo mid hi m) := by
  have inside := here.room (.inl active)
  have low := Nat.lt_of_lt_of_le inside fits
  have fit := Nat.lt_trans inside h.sized
  let out := dst.write k (src.map i)
  have size : hi ≤ out.size := by simpa [out] using fits
  have next : Gathering w src out lo mid hi (i+1) j (k+1) :=
    Progress.left h.pair here active pick (dst.at_write low (src.sized i)) (fun _ p => dst.kept (by omega))
  refine Indices.store (g.body.site 17) dst (j := src.map i) rfl rfl rfl low fit ?_
  refine At.compute (g.body.site 18) 10 (inc k) rfl ?_
  refine At.compute (g.body.site 19) 8 (inc i) rfl (At.jump (g.body.site 20) ?_)
  have changed : Indices.Changed lo hi dst out := .write ⟨here.output.1,inside⟩
  exact prior (At.rebase (more (i+1) j out size next) rfl) changed

theorem right (active : j < hi) (pick : i < mid → (ordering w).le (src.map j) (src.map i)) (s : Bank) :
    PC p pol q 23 m ((state w src dst lo mid hi i j k s).set 12 (reg (src.map j))) (result w src dst lo mid hi m) := by
  have inside := here.room (.inr active)
  have low := Nat.lt_of_lt_of_le inside fits
  have fit := Nat.lt_trans inside h.sized
  let out := dst.write k (src.map j)
  have size : hi ≤ out.size := by simpa [out] using fits
  have next : Gathering w src out lo mid hi i (j+1) (k+1) :=
    Progress.right h.pair here active pick (dst.at_write low (src.sized j)) (fun _ p => dst.kept (by omega))
  refine Indices.store (g.body.site 23) dst (j := src.map j) rfl rfl rfl low fit ?_
  refine At.compute (g.body.site 24) 10 (inc k) rfl ?_
  refine At.compute (g.body.site 25) 9 (inc j) rfl (At.jump (g.body.site 26) ?_)
  have changed : Indices.Changed lo hi dst out := .write ⟨here.output.1,inside⟩
  exact prior (At.rebase (more i (j+1) out size next) rfl) changed

end Merge

end ViveProofs.Libraries.Resident.Stable
