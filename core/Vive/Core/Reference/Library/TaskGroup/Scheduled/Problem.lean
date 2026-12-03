-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Leading
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Round

/-! A problematic observation identifies the first unusable
    acquired job queue after a prefix of proper publications.
    Its witness survives all later effects in the schedule. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open Dialogue (Method)
open Dialogue.Scheduled (Exception)
open Interleaving.Hosted (Driver)
open Lane (Handles)
open Vive.Memory (Interleave)
variable {f : Method p dst} {id : Handles} {d : Driver σ}

def Proper (f : Method p dst) : Mark → Prop
  | .returned _ value => Valid f value
  | .malformed _ | .other => False
  | _ => True

def Honest (f : Method p dst) (xs : List Mark) := ∀ x ∈ xs, Proper f x

theorem Honest.interleave (order : Interleave xs ys log) (left : Honest f xs) (right : Honest f ys) : Honest f log :=
  fun x hx => (order.mem_source hx).elim (left x) (right x)

theorem Honest.append (left : Honest f xs) (right : Honest f ys) : Honest f (xs ++ ys) :=
  fun x hx => (List.mem_append.mp hx).elim (left x) (right x)

theorem stopped_proper (valid : Valid f r.original) (skip : Skipped r w xs) : Honest f (stopped id r w xs) := by
  cases skip <;> simp [Honest,stopped,takeArgs,Proper,valid]

theorem delivered_proper {r : Request} (valid : Valid f r.original) : Honest f (delivered id r ok v) := by
  cases ok <;> simp [Honest,delivered,performing,began,takeArgs,signal,Proper,valid.rest]

theorem LaneLog.honest (ran : LaneLog f id policy pool log) : Honest f log := by
  induction ran with
  | done valid skip => exact stopped_proper valid skip
  | work valid _ _ _ ih => exact (delivered_proper valid).append ih

inductive Problem (f : Method p dst) (id : Handles) (d : Driver σ) : Mark → Prop
  | shape (bad : Malformed d id.queue) : Problem f id d (.malformed id.queue)
  | invalid (sent : Loaded d id.queue value) (bad : ¬Valid f value) : Problem f id d (.acquired id.queue value)

inductive Disrupted (f : Method p dst) (id : Handles) (d : Driver σ) : List Mark → Prop
  | here (fail : Problem f id d x) : Disrupted f id d (x::xs)
  | next (ok : Proper f x) (tail : Disrupted f id d xs) : Disrupted f id d (x::xs)

theorem Disrupted.append (fault : Disrupted f id d xs) (ys : List Mark) : Disrupted f id d (xs ++ ys) := by
  induction fault with
  | here err => exact .here err
  | next ok _ ih => exact .next ok ih

theorem Disrupted.prepend (fault : Disrupted f id d ys) (prefix_ : Honest f xs) : Disrupted f id d (xs ++ ys) := by
  induction xs with
  | nil => exact fault
  | cons head tail ih => exact .next (prefix_ head (by simp)) (ih (fun x hx => prefix_ x (by simp [hx])))

def problematic (f : Method p dst) (id : Handles) (d : Driver σ) : Exception Mark :=
  .possible (Disrupted f id d) (fun _ ys h => h.append ys)

theorem Answers.intact {l : Lane.Linked source p q} (law : Answers l id d) : ¬Disrupted l.method id d log := by
  intro fault
  induction fault with
  | here bad =>
    cases bad with
    | shape malformed =>
      obtain ⟨_,_,out,_,sent,ok,never⟩ := malformed
      have shape := law.lock _ _ _ _ sent
      unfold SharedCell.Operation.responds at shape
      rw [shape,ok] at never
      cases never
    | invalid got no => exact no (law.queue _ got)
  | next _ _ ih => exact ih

end Vive.Core.Reference.Library.TaskGroup.Scheduled
