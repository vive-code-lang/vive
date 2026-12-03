-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace IndexPlan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {w : Window} {a b : Indices} {width k : Nat}
  (g : Setup p q w a b) (small : width ≤ w.n)

def cut (w : Window) (src dst : Indices) (width k : Nat) (s : Bank) :=
  ((state w src dst width k s).set 10 (reg (edge k width w.n))).set 11 (reg (edge k (width+width) w.n))

variable (active : k < w.n) (next : Sweep p pol q m w a b width (edge k (width+width) w.n))
  {src dst : Indices} (buffers : Matches a b src dst) (runs : Runs (Merge.ordering w) src.map w.n width k)
  (written : Written w (width+width) k dst)

include active next buffers runs written g in
private theorem combine (s : Bank) : PC p pol q 15 m (cut w src dst width k s) (result w a b m) := by
  let hi := edge k (width+width) w.n
  obtain ⟨u,v⟩ := buffers.size g.length_a g.length_b
  obtain ⟨pair,rest⟩ := runs.pair (Nat.le_of_lt active)
  obtain ⟨cost,ok,ys,ran,post⟩ := Merge.worker (pol := pol) (m := m) (dst := dst) g.merge
    ⟨g.valid,Edge.upper,Nat.le_trans Edge.upper u,pair⟩ (Nat.le_trans Edge.upper v) g.comparison
  have updated := buffers.change (.refl src) post.changed.toSame
  refine At.call g.target (g.body.site 15) (·.set 3 ys.slot) ran rfl (by exact Nat.le_refl 7) (restore_set (by simp) rfl) ?_
  cases ok with
  | false =>
    exact At.finish (g.body.site 26) (args w src ys) rfl ⟨src,ys,rfl,rfl,updated,by simp,post.refused⟩
  | true =>
    refine At.write (g.body.site 16) 8 hi.toUInt64 rfl (At.jump (g.body.site 17) ?_)
    have fill := written.extend active post.changed (post.run_ rfl)
    exact At.rebase (next src ys updated rest fill) rfl

private theorem offset {pos n width : Nat} (low : pos ≤ n) : pos.toUInt64 + (min width (n-pos)).toUInt64 = (edge pos width n).toUInt64 :=
  (add ..).trans (congrArg Nat.toUInt64 (Edge.offset low))

include active next buffers runs written g small in
theorem compute (s : Bank) : PC p pol q 9 m (state w src dst width k s) (result w a b m) := by
  have le := Nat.le_of_lt active
  have bound := w.sized
  have fit := Nat.lt_of_le_of_lt small bound
  let mid := edge k width w.n
  have middle : mid ≤ w.n := Edge.upper
  refine At.compute (g.body.site 9) 9 (word_sub le) rfl ?_
  refine selectMin (g.body.site 10) fit (right := w.n-k) (by omega) rfl rfl ?_
  refine At.compute (g.body.site 11) 10 (offset (width := width) le) rfl ?_
  refine At.compute (g.body.site 12) 9 (word_sub middle) rfl ?_
  refine selectMin (g.body.site 13) fit (right := w.n-mid) (by omega) rfl rfl ?_
  have last : mid.toUInt64 + (min width (w.n-mid)).toUInt64 = (edge k (width+width) w.n).toUInt64 :=
    (offset middle).trans (congrArg Nat.toUInt64 Edge.twice)
  refine At.compute (g.body.site 14) 11 last rfl ?_
  exact At.rebase (combine g active next buffers runs written) rfl

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
