-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Reader

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

variable {α : Type} [ToJson α] [FromJson α]

def Batch (spec : Schema α) (xs : List α) (docs : List String) := docs.mapM read = .ok (xs.map spec.project)

theorem batch_cons (spec : Schema α) (x : α) (s : String) :
    Batch spec (x::xs) (s::docs) ↔ read s = .ok (spec.project x) ∧ Batch spec xs docs := by
  unfold Batch
  rw [List.map_cons,List.mapM_cons]
  cases read (α := α) s <;> cases docs.mapM (read (α := α)) <;>
    simp [bind,Except.bind,pure,Except.pure]

/-- Validate the loader's sequence of file contents against the
    producers, preserving order and the number of dependencies. -/
def certifyAll (spec : Schema α) (xs : List α) (docs : List String) : Result (PLift (Batch spec xs docs)) :=
  match xs,docs with
  | [],[] => .ok ⟨rfl⟩
  | x::xs,d::ds => do
    let first ← certify spec x d
    let more ← certifyAll spec xs ds
    return ⟨(batch_cons spec x d).mpr ⟨first.restore,more.down⟩⟩
  | _,_ => .error "different number of archive files and issued values"

private theorem valid_size {spec : Schema α} (ok : Batch spec xs docs) : xs.length = docs.length := by
  have seen {ys : List α} {ls : List String} (ran : ls.mapM read = .ok ys) : ys.length = ls.length := by
    induction ls generalizing ys with
    | nil => cases ran; rfl
    | cons s ss ih =>
      rw [List.mapM_cons] at ran
      obtain ⟨_,_,more⟩ := Result.bind_ok ran
      obtain ⟨_,next,rest⟩ := Result.bind_ok more
      cases rest; simp only [List.length_cons,ih next]
  simpa only [List.length_map] using seen ok

theorem certifyAll_iff (spec : Schema α) (xs : List α) (docs : List String) :
    (certifyAll spec xs docs).isOk ↔ Batch spec xs docs := by
  constructor
  · intro yes
    cases h : certifyAll spec xs docs <;> rw [h] at yes
    · contradiction
    rename_i found; exact found.down
  intro ok
  induction xs generalizing docs with
  | nil =>
    have size := valid_size ok
    cases docs <;> first | rfl | contradiction
  | cons x xs ih =>
    have size := valid_size ok
    cases docs with
    | nil => contradiction
    | cons s ds =>
      obtain ⟨one,more⟩ := (batch_cons spec x s).mp ok
      have good := (certify_iff spec x s).mpr one
      have checked := ih _ more
      rw [certifyAll]
      cases a : certify spec x s <;> rw [a] at good
      · contradiction
      cases b : certifyAll spec xs ds <;> rw [b] at checked
      · contradiction
      · rfl

theorem serialized {docs : List String} (ok : docs.mapM read = .ok us) : Serialized us := by
  intro u m
  obtain ⟨_,_,ran⟩ := (mapM_iff ok).mp m
  obtain ⟨_,_,got⟩ := Result.bind_ok ran
  exact ⟨_,got⟩

end ViveProofs.Packages.Codec.Text
