-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Interval

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Interval

abbrev has (x : Interval) (i : Nat) := x.lo ≤ i ∧ i < x.hi

theorem take_one (x : Interval) (d : Bool) (i : Nat) : (x.next d).has i ↔ x.has i ∧ x.pick d ≠ some i := by
  by_cases lt : x.live <;> cases d <;> simp [next,pick,rank,lt,has] <;> unfold live at lt <;> omega

theorem pick_in (x : Interval) (h : x.pick d = some i) : x.has i := by
  unfold pick at h; split at h
  · rename_i lt
    cases d <;> simp [rank] at h <;> unfold has live at * <;> omega
  · contradiction

def consume (x : Interval) : List Bool → Interval
  | [] => x
  | b::bs => (x.next b).consume bs

def selected (x : Interval) : List Bool → List Nat
  | [] => []
  | b::bs => (x.pick b).toList ++ (x.next b).selected bs

theorem remaining (x : Interval) (ds : List Bool) : (x.consume ds).length = x.length - ds.length := by
  induction ds generalizing x with
  | nil => simp [consume]
  | cons b bs ih => simp [consume,ih,length_next]; omega

theorem partition (x : Interval) (ds : List Bool) (i : Nat) :
    (x.consume ds).has i ↔ x.has i ∧ i ∉ x.selected ds := by
  induction ds generalizing x with
  | nil => simp [selected,consume]
  | cons b bs ih =>
    rw [consume,ih,take_one,selected]
    cases x.pick b <;> simp [and_assoc,eq_comm]

theorem selected_has (x : Interval) (ds : List Bool) (h : i ∈ x.selected ds) : x.has i := by
  induction ds generalizing x with
  | nil => simp [selected] at h
  | cons b bs ih =>
    rw [selected,List.mem_append] at h
    rcases h with yes|more
    · apply pick_in x (d:=b); cases eq : x.pick b <;> simp_all
    · exact ((x.take_one b i).mp (ih _ more)).1

theorem once (x : Interval) (ds : List Bool) : (x.selected ds).Nodup := by
  induction ds generalizing x with
  | nil => simp [selected]
  | cons b bs ih =>
    rw [selected]
    cases eq : x.pick b with
    | none => exact ih _
    | some i =>
      refine List.nodup_cons.mpr ⟨?_,ih _⟩
      intro h
      exact ((x.take_one b i).mp ((x.next b).selected_has bs h)).2 eq

theorem complete (x : Interval) (ds : List Bool) (enough : x.length ≤ ds.length) (i : Nat) :
    i ∈ x.selected ds ↔ x.has i := by
  refine ⟨x.selected_has ds,?_⟩
  intro h
  by_cases miss : i ∈ x.selected ds
  · exact miss
  have fail := (x.partition ds i).2 ⟨h,miss⟩
  have len := x.remaining ds
  unfold has length at *
  omega

end Interval

end Range

end ViveProofs.Libraries.BTree
