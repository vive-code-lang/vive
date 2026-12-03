-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Windows.Shape

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

/-- Worker order is reversed when the first worker starts at a
    named lower cut. The first window in address order begins at zero. -/
def order (forward : Bool) (raw : List Window) := if forward then raw else raw.reverse

inductive Layout (forward : Bool) : List Window → Partition → Prop where
  | cuts (joined : Joins first tail cuts last) :
    Layout forward ((root,none,first) :: tail) ⟨root,cuts.toArray,last,forward⟩

inductive Partitioned : List Worker → Partition → Prop where
  | ordered (source : Captured ws (head :: tail))
      (layout : Layout head.2.1.isNone (order head.2.1.isNone (head :: tail)) p) :
      Partitioned ws p

private def describe (forward : Bool) (ordered : Array Window) : Option Partition := do
  let (root,none,first) := ordered[0]! | none
  let ⟨cuts,extent⟩ ← gather (ordered.extract 1 ordered.size) first
  return ⟨root,cuts,extent,forward⟩

private theorem shape : partition? s = (s.workers.mapM window? >>= fun raw =>
    let forward := raw[0]!.2.1.isNone
    describe forward (if forward then raw else raw.reverse)) := by
  unfold partition? describe gather
  simp only [pure_bind]
  congr 1
  funext raw
  generalize (if raw[0]!.2.1.isNone then raw else raw.reverse)[0]! = first
  obtain ⟨root,lo,hi⟩ := first
  cases lo <;> dsimp only
  · congr 2
    funext w r
    obtain ⟨_,bound,_⟩ := w
    cases bound <;> rfl

private theorem describe_iff {xs : List Window} (some_ : xs ≠ []) :
    describe forward xs.toArray = some p ↔ Layout forward xs p := by
  obtain _ | ⟨⟨root,lo,first⟩,tail⟩ := xs
  · contradiction
  have one : ((root,lo,first) :: tail).toArray[0]! = (root,lo,first) := by simp
  have rest : ((root,lo,first) :: tail).toArray.extract 1 ((root,lo,first) :: tail).length = tail.toArray := by simp
  unfold describe
  simp only [one,List.size_toArray,rest]
  cases lo
  · constructor
    · intro ok
      cases h : gather tail.toArray first with
      | none => simp [h] at ok
      | some r =>
        obtain ⟨cuts,extent⟩ := r
        simp [h] at ok
        subst p
        exact .cuts (gather_iff.mp h)
    · rintro ⟨links⟩
      have hit := (gather_iff (xs := tail.toArray) (cuts := _)).mpr links
      simp [hit]
  · constructor <;> intro h <;> cases h

private theorem orient_iff {head : Window} {tail : List Window} :
    (let raw := (head :: tail).toArray
     let dir := raw[0]!.2.1.isNone
     describe dir (if dir then raw else raw.reverse) = some p) ↔
      Layout head.2.1.isNone (order head.2.1.isNone (head :: tail)) p := by
  have one : (head :: tail).toArray[0]! = head := by simp
  dsimp only
  rw [one]
  cases head.2.1.isNone <;> simp [order,describe_iff]

theorem partition_iff (nonempty : s.workers.size > 0) :
    partition? s = some p ↔ Partitioned s.workers.toList p := by
  rw [shape]
  constructor
  · intro ok
    cases h : s.workers.mapM window? with
    | none => simp [h] at ok
    | some xs =>
      have captures := captured_iff.mp h
      have n := captures.count
      obtain ⟨_ | ⟨head,tail⟩⟩ := xs
      · change s.workers.size = 0 at n; omega
      · rw [h] at ok
        exact .ordered captures (orient_iff.mp ok)
  · rintro ⟨captured,layout⟩
    rw [(captured_iff (xs := _)).mpr captured]
    exact orient_iff.mpr layout

theorem parsed_partition (ok : scope path group body = .ok s) :
    partition? s = some p ↔ Partitioned s.workers.toList p := by
  have num := (scope_iff.mp ok).size.1
  apply partition_iff
  simp only [Concurrency.Scope.workers,Array.size_append]
  omega

end ViveProofs.Scheduling.Scope.Windows
