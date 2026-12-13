-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Loop
import ViveProofs.Libraries.Resident.Stable.Comparator

namespace ViveProofs.Libraries.Resident.Stable.Merge

open Vive.Core Reference Library IndexedSort

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  body : Body q (IndexMerge.code true cmp.name) 6
  worker : Shared.Layout p cmp.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let cmp ← target p q 9
  return ⟨cmp,(← body? q (IndexMerge.code true cmp.name) 6).down,← Shared.read p cmp.proc⟩

def reader (w : Window) : IndexMerge.Reader true :=
  ⟨w.slice w.initial,w.policyRef,w.order,w.read w.initial,w.n,w.sized,w.mayRefuse⟩

abbrev ordering (w : Window) := original w.order (w.read w.initial)
abbrev args (w : Window) := IndexMerge.args (reader w)
abbrev Response (w : Window) := IndexMerge.Response (reader w)

structure Valid (w : Window) (src : Indices) (lo mid hi : Nat) : Prop where
  valid : w.Valid w.initial
  below : hi ≤ w.n
  input : hi ≤ src.size
  pair : Pair (ordering w) src.map lo mid hi

theorem reads (valid : w.Valid w.initial) (cmp : Compares Window.sharedArgs p q w) :
    IndexMerge.Compares (reader w) p q pol m := by
  intro i j a b _
  obtain ⟨fuel,r,run,post⟩ := cmp pol m w.initial valid i j a b
  exact ⟨fuel,r,run,by cases r <;> exact post⟩

theorem worker (g : Layout p q) (h : Valid w src lo mid hi) (fits : hi ≤ dst.size)
    (cmp : Compares Window.sharedArgs p g.cmp.proc w) :
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (args w src dst lo mid hi)) m ok
      (args w src ys lo mid hi) m ∧ Response w dst ys lo hi ok := by
  exact IndexMerge.worker g.body ⟨h.below,h.input,h.pair⟩ fits (reads h.valid cmp)

end ViveProofs.Libraries.Resident.Stable.Merge
