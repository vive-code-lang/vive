-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Quiet
import ViveProofs.CoreSyntax.Dispatch.Rows
import Vive.Core.Check.Elaboration

/-! Original rows without per-operand expansion. This profile
    is read from the initial procedure, independently of the
    subsequent compiler intermediates. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core

def Paths (ln : Line) :=
  (∀ t ∈ ln.words.tail, FieldProjection.path? t = none) ∧
  ∀ dst src keys, ln.words = "read.place" :: dst :: src :: keys →
    Check.PlaceOperands.measurePath? (Check.Continuation.split keys).1 = none

private theorem irrelevant (h : Paths ln) (d : Proc) : Check.PlaceOperands.relevant d ln = false := by
  unfold Check.PlaceOperands.relevant
  obtain ⟨h,plain⟩ := h
  generalize ln.words = ws at *
  split
  case h_1 dst src =>
    change (((FieldProjection.path? dst).bind _).isSome ||
      (((FieldProjection.path? src).bind _).isSome && _)) = false
    rw [h dst (by simp),h src (by simp)]; rfl
  case h_2 dst src keys =>
    change (((FieldProjection.path? dst).bind _).isSome || ((FieldProjection.path? src).bind _).isSome || _) = false
    rw [h dst (by simp),h src (by simp),plain _ _ _ rfl]; rfl
  case h_3 dst rest _ =>
    change ((FieldProjection.path? dst).bind _).isSome = false
    rw [h dst (by simp)]; rfl
  case h_5 =>
    rw [List.any_eq_false]
    intro arg mem
    change ¬(((FieldProjection.path? arg).bind _).any _) = true
    rw [h arg mem]
    simp
  all_goals rfl

structure Direct (ln : Line) : Prop where
  early : Early.Inert ln
  indexed : ¬CoreSyntax.Dispatch.Indexed ln.words
  parallel : ln.words.head? ≠ some "parallel dispatch"
  matching : ln.words.head? ≠ some "match call"
  view : ln.words.head? ≠ some "view.open"
  paths : Paths ln
  literals : Check.Elaboration.byteLiteralOperands ln = []

theorem Direct.call (h : Direct ln) : ln.words.head? ≠ some "call" := by
  intro found
  have bad := h.early.1
  cases ws : ln.words with
  | nil => simp [ws] at found
  | cons k ks =>
    have e : k = "call" := by simpa [ws] using found
    simp [ws,e,Early.calls] at bad

def Unchanged (xs : Array Line) := ∀ ln ∈ xs, Direct ln

theorem Unchanged.quiet (h : Unchanged xs) : Bound.Quiet xs := by
  refine ⟨Array.any_eq_false.mpr ?_,fun ln mem => (h ln mem).early⟩
  intro i fit
  simp [(h _ (Array.getElem_mem fit)).parallel]

theorem Unchanged.prepare (h : Unchanged d.body) (fields : d.priorityFields? = none) : Check.Elaboration.needsPreparation d {} = false := by
  rw [Check.Elaboration.needsPreparation,fields]
  change (false || _) = false
  rw [Bool.false_or,Array.any_eq_false]
  intro i fit
  have line := h _ (Array.getElem_mem fit)
  simp [line.call,line.view,irrelevant line.paths d,line.literals]

structure Profile (d : Proc) : Prop where
  values : d.valueInputs = []
  stage : (d.body[0]?).map (·.words) ≠ some ["stage","results"]
  rows : Unchanged d.body
  fields : d.priorityFields? = none

end ViveProofs.CoreSyntax.StorageOp.Original
