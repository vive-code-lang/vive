-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Outcome
import ViveProofs.Libraries.Resident.Stable.Model.Motion

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

/-- Stateful projections can promise a fixed order on residents.
    This law only constrains the ordering of keys actually returned. -/
def Reflects (h : Hooks) (ord : Order Value) :=
  ∀ {x y k l u v s t}, h.method_ x u (some k) v → h.method_ y s (some l) t →
    (h.projection.order.le k l ↔ ord.le x y)

theorem Scanned.reflects (g : Scanned w h pol m true keys after) (orders : Reflects h ord)
    (a : i < w.n) (b : j < w.n) :
    g.rows.order.le (g.rows.values i) (g.rows.values j) ↔ ord.le (w.read w.initial i) (w.read w.initial j) := by
  have same : keys.size = w.n := g.width
  obtain ⟨_,_,x⟩ := g.read.calls (i := i) (Nat.zero_le _) (by omega)
  obtain ⟨_,_,y⟩ := g.read.calls (i := j) (Nat.zero_le _) (by omega)
  exact orders x y

theorem Outcome.stable (result : Outcome w h mode pol m true ys after) (orders : Reflects h ord) :
    Stable.SortedStable ord (w.read w.initial) (w.read ys) w.n := by
  cases result with
  | short bound =>
    have sorted := (OrderedRange.small (o := ord) (xs := w.read w.initial) (lo := 0) bound).all
    exact Stable.Motion.same.stable sorted
  | sorted scan result_ _ moved =>
    have sorted := (result_.sorted _ rfl).sorted
    rw [scan.width] at sorted
    obtain ⟨plan,rank⟩ := sorted.full
    refine ⟨_,Stable.Ordered.of_indices plan ?_ moved.exact_⟩
    intro i j low high
    have a := plan.bound i (Nat.lt_of_le_of_lt low high)
    have b := plan.bound j high
    have pair_ := rank i j low high
    exact ⟨(scan.reflects orders a b).mp pair_.1,fun rev => pair_.2 ((scan.reflects orders b a).mpr rev)⟩

end ViveProofs.Libraries.Resident.Cached
