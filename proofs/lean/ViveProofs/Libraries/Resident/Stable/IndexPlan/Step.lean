-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace IndexPlan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {policy : Bool} {w : IndexMerge.Reader policy} {a b : Indices} {P : Post} {width k : Nat}
  (g : Planner w p pol q m a b P) (small : width ≤ w.n)

def cut (w : IndexMerge.Reader policy) (src dst : Indices) (width k : Nat) (s : Bank) :=
  ((state w src dst width k s).set (w.offset 8) (reg (edge k width w.n))).set (w.offset 11) (reg (edge k (width+width) w.n))

variable (active : k < w.n) (next : Sweep w p pol q m a b P width (edge k (width+width) w.n))
  {src dst : Indices} (buffers : Matches a b src dst) (runs : Runs (ordering w) src.map w.n width k)
  (written : Written w (width+width) k dst)

include active next buffers runs written g in
private theorem combine (s : Bank) : PC w p pol q 14 m (cut w src dst width k s) P := by
  let hi := edge k (width+width) w.n
  obtain ⟨u,v⟩ := buffers.size g.length_a g.length_b
  obtain ⟨pair,rest⟩ := runs.pair (Nat.le_of_lt active)
  obtain ⟨cost,ok,ys,ran,post⟩ := IndexMerge.worker (pol := pol) (m := m) (dst := dst) g.merge
    ⟨Edge.upper,Nat.le_trans Edge.upper u,pair⟩ (Nat.le_trans Edge.upper v) g.reads
  have updated := buffers.change (.refl src) post.changed.toSame
  cases policy <;> (
    refine At.call g.target (g.site 14) (·.set (w.offset 2) ys.slot) ran rfl (restore_set rfl (by simp [IndexMerge.Reader.offset,IndexMerge.withPolicy])) ?_
    cases ok with
    | false =>
      exact At.rebase (g.refused updated (post.refused rfl)) rfl
    | true =>
      refine At.set (g.site 15) hi.toUInt64 rfl (At.jump (g.site 16) ?_)
      have fill := written.extend active post.changed (post.run_ rfl)
      exact At.rebase (next src ys updated rest fill) rfl)

private theorem offset {pos n width : Nat} (low : pos ≤ n) : pos.toUInt64 + (min width (n-pos)).toUInt64 = (edge pos width n).toUInt64 :=
  (add ..).trans (congrArg Nat.toUInt64 (Edge.offset low))

include active next buffers runs written g small in
theorem compute (s : Bank) : PC w p pol q 8 m (state w src dst width k s) P := by
  have le := Nat.le_of_lt active
  have bound := w.sized
  have fit := Nat.lt_of_le_of_lt small bound
  let mid := edge k width w.n
  have middle : mid ≤ w.n := Edge.upper
  cases policy <;> (
    refine At.bin (g.site 8) (word_sub le) rfl ?_
    refine selectMin (g.site 9) fit (right := w.n-k) (by omega) rfl rfl ?_
    refine At.bin (g.site 10) (offset (width := width) le) rfl ?_
    refine At.bin (g.site 11) (word_sub middle) rfl ?_
    refine selectMin (g.site 12) fit (right := w.n-mid) (by omega) rfl rfl ?_
    have last : mid.toUInt64 + (min width (w.n-mid)).toUInt64 = (edge k (width+width) w.n).toUInt64 :=
      (offset middle).trans (congrArg Nat.toUInt64 Edge.twice)
    refine At.bin (g.site 13) last rfl ?_
    exact At.rebase (combine g active next buffers runs written) rfl)

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
