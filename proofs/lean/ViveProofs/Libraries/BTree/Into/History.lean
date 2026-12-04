-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Reader
import ViveProofs.Libraries.BTree.Into.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

/-- Every successful step transfers the actual occupied slot.
    The resulting storage has exactly the remaining original residents. -/
inductive History (v : Arena) (p : Checked) (pol : RunPolicy) (q : Bool → CheckedProc) (m : Memory) :
    Interval → Cursor → List Bool → Cursor → Prop where
  | nil : History v p pol q m x s [] s
  | step (ran : Returns p pol cost (Machine.frame (q d) (Reader.args v x s none)) m (decide x.live)
        (Reader.args v (x.next d) t (Step.output v x d)) m) (side : Step.Effect v x s d t)
      (next_ : History v p pol q m (x.next d) t ds out) : History v p pol q m x s (d::ds) out

theorem history (q : Bool → CheckedProc) (g : ∀ b, Reader.Layout p (q b) b) (fit : Fits v z)
    (ok : Consuming v s x) (ds : List Bool) :
    ∃ out, History v p pol q m x s ds out ∧ Consuming v out (x.consume ds) := by
  induction ds generalizing x s with
  | nil => exact ⟨s,.nil,ok⟩
  | cons d ds ih =>
    obtain ⟨_,t,ran,ready,effect⟩ := Reader.worker (pol:=pol) (m:=m) (g d) fit ok
    obtain ⟨out,trail,valid⟩ := ih ready
    exact ⟨out,.step ran effect trail,valid⟩

theorem unread (q : Bool → CheckedProc) (g : ∀ b, Reader.Layout p (q b) b) (fit : Fits v z)
    (ds : List Bool) :
    ∃ out, History v p pol q m (whole v) (begin_ v) ds out ∧
      Consuming v out ((whole v).consume ds) ∧ ((whole v).selected ds).Nodup ∧
      ∀ j value, out.cells[j]? = some (some value) ↔
        ∃ i, i < v.n ∧ i ∉ (whole v).selected ds ∧ j = v.slot i ∧ value = v.pair i := by
  obtain ⟨out,ran,ok⟩ := history (pol:=pol) (m:=m) q g fit Consuming.init ds
  refine ⟨out,ran,ok,Interval.once ..,fun j val => ?_⟩
  rw [ok.items.member]
  simp only [Interval.partition]
  simp [whole,Interval.has,and_assoc]

end Into

end ViveProofs.Libraries.BTree
