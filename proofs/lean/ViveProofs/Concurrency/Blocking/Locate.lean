-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Frames

/-! # Locating a runnable actor in the scheduler tree

    Lookup identifies the full task at the path used by the
    model. The physical leaves beneath a collecting join carry
    the outcomes of both actors being retired. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Routing (subtree)

private theorem locate_append (xs ys : Actor) (t : Task) :
    locate (xs++ys) t = (subtree (path xs) t).bind (locate ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons b rest ih => cases t <;> cases b <;> first | rfl | exact ih _

theorem Aligned.part {child : Task} (ok : Aligned [] t v) (pick : subtree (path who) t = some child) : Aligned who child v := by
  intro tail
  simpa only [locate_append,pick,Option.bind,List.nil_append] using ok (who++tail)

theorem Aligned.find (ok : Aligned [] t v) (pick : v.actors.lookup who = some cur) :
    ∃ child, subtree (path who) t = some child ∧ mark child = cursor cur := by
  have eq := ok who
  rw [List.nil_append,pick,locate_subtree] at eq
  cases h : subtree (path who) t <;> simp [h] at eq
  exact ⟨_,rfl,eq.symm⟩

theorem Aligned.worker (ok : Aligned [] t v) (pick : v.actors.lookup who = some (.run x)) :
    ∃ a, subtree (path who) t = some (.active a) ∧ live a = x := by
  obtain ⟨child,found,kind⟩ := ok.find pick
  cases child with
  | active a => exact ⟨a,found,Node.running.inj kind⟩
  | joining => contradiction
  | returned stop _ _ => cases stop <;> contradiction

private theorem done (kind : mark t = Node.done tag slots) : ∃ h b, t = .returned (.returned tag slots) h b := by
  cases t <;> try contradiction
  rename_i stop _ _
  cases stop <;> try contradiction
  cases kind
  exact ⟨_,_,rfl⟩

theorem Aligned.collect (ok : Aligned [] t v) (at_ : v.actors.lookup who = some (.join pc))
    (left : v.actors.lookup (who++[true]) = some (.done l x)) (right : v.actors.lookup (who++[false]) = some (.done r y)) :
    ∃ a f cut lh lb rh rb, subtree (path who) t = some
      (.joining a f cut (.returned (.returned l x.frame.slots) lh lb) (.returned (.returned r y.frame.slots) rh rb)) := by
  obtain ⟨u,here,kind⟩ := ok.find at_
  have part := ok.part here
  have ls := part [true]
  have rs := part [false]
  rw [left] at ls
  rw [right] at rs
  cases u <;> try contradiction
  rename_i a f cut lr rr
  have le : mark lr = Node.done l x.frame.slots := Option.some.inj ls.symm
  have re : mark rr = Node.done r y.frame.slots := Option.some.inj rs.symm
  obtain ⟨_,_,rfl⟩ := Blocking.done le
  obtain ⟨_,_,rfl⟩ := Blocking.done re
  exact ⟨_,_,_,_,_,_,_,here⟩

theorem Bodies.subtree (valid : Bodies p t) (here : Routing.subtree xs t = some child) : Bodies p child := by
  induction xs generalizing t with
  | nil => cases here; exact valid
  | cons b rest ih =>
    cases t <;> try contradiction
    cases b
    · exact ih valid.1 here
    · exact ih valid.2.1 here

end ViveProofs.Concurrency.Blocking
