-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Branch.Done
import ViveProofs.Libraries.BTree.Repack.Branch.Child
import ViveProofs.Libraries.BTree.Repack.Branch.Separator
import ViveProofs.Libraries.BTree.Repack.Leaf.Worker

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def Walk (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post) (x : Source) (h : Nat) :=
  ∀ {w a top lo n next}, Space w a top n → Size a h n → lo+n ≤ x.data.n → 10^h < UInt64.size → next < UInt64.size →
    (∀ out stop, Built x.data w a top lo n h out stop → Runs p pol q m P 26 (x.pending out stop lo next)) →
    Runs p pol q m P 11 (x.active w top (lo+n) next a n h)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post} {x : Source}

namespace Branch

/-- Enter the rightmost child directly, then pop each separator
    and resume the child to its left. -/
private theorem children (g : Layout q) (descend : Walk p pol q m P x h) (t : Size a (h+1) n)
    (sp : Space w a top n) (last : lo+n ≤ x.data.n) (digit : 10^h < UInt64.size) (saved : next < UInt64.size)
    (done : ∀ out stop, Built x.data w a top lo n (h+1) out stop → Runs p pol q m P 26 (x.pending out stop lo next)) :
    ∀ i z start, i ≤ t.keys → Progress t x.data w lo top next z start i (i+1) →
      Runs p pol q m P 11 (x.active z start (t.right lo i) (prior a next i) (address top i) (t.len i) h) := by
  have visit (i : Nat) (z : Indices) (start : Nat) (low : i ≤ t.keys)
      (r : Progress t x.data w lo top next z start i (i+1))
      (tail : ∀ out stop, Progress t x.data w lo top next out stop i i →
        Runs p pol q m P 26 (x.pending out stop (t.left lo i) (prior a next i))) :
      Runs p pol q m P 11 (x.active z start (t.right lo i) (prior a next i) (address top i) (t.len i) h) := by
    have right := Nat.le_trans (t.ranks lo low).2.2 last
    have after : prior a next i < UInt64.size := by
      have := sp.full; have := sp.fit; have := t.narrow
      unfold prior; split <;> omega
    exact descend (r.space sp low) (t.child i (notRoot sp i)) right digit after
      (fun out stop sub => tail out stop (r.install sp low sub))
  intro i
  induction i with
  | zero =>
    intro z start low r
    refine visit _ z start low r (fun out stop ready => ?_)
    rw [t.first]
    exact done out stop (ready.done sp last)
  | succ i ih =>
    intro z start low r
    refine visit _ z start low r (fun out stop ready => ?_)
    have lt : i < t.keys := low
    have live := Nat.lt_of_lt_of_le (t.rankOrder lo lt) (t.endRank lo ▸ last)
    rw [t.middle,separator]
    exact resume g x live (ready.waiting i (by omega)) (sp.move ready.size).fit
      (ih _ stop (Nat.le_of_lt lt) (ready.pop sp last lt))

theorem worker (g : Layout q) (descend : Walk p pol q m P x h) : Walk p pol q m P x (h+1) := by
  intro w a top lo n next sp t last digit saved done
  have short : 10^h < UInt64.size := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) digit
  have len : n < UInt64.size := by have := x.data.fit;omega
  refine Queue.worker t g x sp digit saved len ?_
  intro z ready edge
  rw [←t.endRank lo]
  exact children g descend t sp last short saved done t.keys z _ (Nat.le_refl _) (Progress.init ready edge)

end Branch

theorem walk (g : Layout q) (x : Source) (h : Nat) : Walk p pol q m P x h := by
  induction h with
  | zero =>
    intro w a top lo n next sp t last _ _ done
    exact Leaf.worker g x sp t last done
  | succ h ih => exact Branch.worker g ih

end ViveProofs.Libraries.BTree.Repack
