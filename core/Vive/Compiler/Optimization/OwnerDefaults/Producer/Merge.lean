-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Gaps

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

def Separated (rs : ZeroRanges) := rs.Pairwise fun a b => a.2 < b.1
private def Backwards (rs : ZeroRanges) := rs.Pairwise fun a b => b.2 < a.1
private def After (rs : ZeroRanges) (r : Interval) := ∀ s ∈ rs, s.1 ≤ r.1

private theorem push_cells {r : Interval} (order : After acc r) :
    Covered (Observed.push r acc) k ↔ Includes r k ∨ Covered acc k := by
  cases acc with
  | nil => simp [Observed.push]
  | cons s xs =>
    obtain ⟨lo,hi⟩ := s
    simp only [Observed.push]
    split
    · have le : lo ≤ r.1 := order (lo,hi) List.mem_cons_self
      have eq : Includes (lo,max r.2 hi) k ↔ Includes r k ∨ Includes (lo,hi) k := by simp [Includes]; omega
      rw [covered_cons,eq,covered_cons,or_assoc]
    · exact covered_cons

private theorem push_after {x r : Interval} (old : After acc x) (next : r.1 ≤ x.1) :
    After (Observed.push r acc) x := by
  cases acc with
  | nil => simpa [Observed.push,After] using next
  | cons s xs =>
    rcases s with ⟨lo,hi⟩
    simp only [Observed.push]
    split
    · exact List.forall_mem_cons.mpr (List.forall_mem_cons.mp old)
    · exact List.forall_mem_cons.mpr ⟨next,old⟩

private theorem push_good {r : Interval} (inside : r.1 < r.2 ∧ r.2 ≤ n)
    (bounds : Bounded n acc) (spaced : Backwards acc) :
    Bounded n (Observed.push r acc) ∧ Backwards (Observed.push r acc) := by
  cases acc with
  | nil => simp [Observed.push,Bounded,Backwards,inside]
  | cons s xs =>
    rcases s with ⟨lo,hi⟩
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bounds
    have here : lo < hi ∧ hi ≤ n := head
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp spaced
    simp only [Observed.push]
    split
    · have merge : lo < max r.2 hi ∧ max r.2 hi ≤ n := by omega
      exact ⟨List.forall_mem_cons.mpr ⟨merge,tail⟩,List.pairwise_cons.mpr ⟨before,rest⟩⟩
    · refine ⟨List.forall_mem_cons.mpr ⟨inside,bounds⟩,List.pairwise_cons.mpr ⟨?_,spaced⟩⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|old
      · change hi < r.1; omega
      · have le : s.2 < lo := before s old
        omega

private theorem merge_good {xs : ZeroRanges}
    (bounds : Bounded n xs) (ordered : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (prior : Bounded n acc) (spaced : Backwards acc) (before : ∀ r ∈ xs, After acc r) :
    let rs := Observed.merge xs acc
    Bounded n rs ∧ Separated rs ∧ ∀ k, Covered rs k ↔ Covered xs k ∨ Covered acc k := by
  induction xs generalizing acc with
  | nil =>
    rw [Observed.merge]
    refine ⟨?_,?_,?_⟩
    · simpa [Bounded] using prior
    · simpa [Separated,Backwards,List.pairwise_reverse] using spaced
    · intro k; simp [Covered]
  | cons r rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨here,order⟩ := List.pairwise_cons.mp ordered
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp before
    obtain ⟨bound,spaced⟩ := push_good head prior spaced
    obtain ⟨ok,seq,entries⟩ := ih tail order bound spaced (fun x h => push_after (more x h) (here x h))
    refine ⟨ok,seq,?_⟩
    intro k
    rw [Observed.merge,entries,push_cells one,covered_cons]
    simp [or_comm,or_assoc,or_left_comm]

theorem coalesced (bounds : Bounded n xs) :
    let rs := Observed.merge (xs.mergeSort (fun a b => a.1 ≤ b.1)) []
    Bounded n rs ∧ Separated rs ∧ ∀ k, Covered rs k ↔ Covered xs k := by
  obtain ⟨valid,order,cover⟩ := merge_good (acc := []) (n := n)
    (fun r h => bounds r (List.mem_mergeSort.mp h)) (sorted Prod.fst xs)
    (by simp [Bounded]) (by simp [Backwards]) (by simp [After])
  refine ⟨valid,order,?_⟩
  intro k
  rw [cover]
  simp [Covered,List.mem_mergeSort]

end Vive.Compiler.Optimization.OwnerDefaults.Producer
