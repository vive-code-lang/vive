-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Frames
import ViveProofs.Scheduling.Admission.Host
import Vive.Compiler.Correspondence.Tasks.History.Turns

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Scheduler (Task Activation)
open Vive.Compiler.Correspondence.Tasks.History (Stamp)

abbrev Vote := CheckedProc × Bool

def choice (a : Activation) (t : Task) : Option Vote :=
  if gate a then some (a.frame.proc,issued t) else none

def ballot (s : Stamp) :=
  match s.before with
  | .active a => choice a s.after
  | _ => none

abbrev height (plan : Plan p) (q : CheckedProc) := level plan.rank q 0

def eligible (plan : Plan p) (bound : Nat) (q : CheckedProc) :=
  (q.decl.name ∈ owners p ∧ q ∈ p.procs) ∧ conditional q ∧ 0 < height plan q ∧ height plan q = bound

def valid (plan : Plan p) (bound : Nat) : Option Vote → Prop
  | none => True
  | some (q,_) => eligible plan bound q

def remaining (plan : Plan p) (bound : Nat) : Option Vote → Nat
  | none => bound
  | some (q,ok) => if ok then height plan q - 1 else 0

theorem valid.empty (v : valid plan 0 vote) : vote = none := by
  cases vote with
  | none => rfl
  | some a =>
    obtain ⟨_,_⟩ := a
    obtain ⟨_,_,pos,le⟩ := v
    omega

def Move (plan : Plan p) (n : Nat) (t : Task) (vote : Option Vote) :=
  valid plan n vote ∧ Bounded plan (remaining plan n vote) t

variable {plan : Plan p} {a : Activation}

theorem launched (cur : Focus plan a.frame a.stack limit) (yes : gate a)
    (done : Scheduler.active p cfg policy a w = .ok (t,v)) : Move plan limit t (choice a t) := by
  obtain ⟨_,_,line⟩ := instruction yes
  obtain ⟨cond,eq,no,more⟩ := (plan.rule cur.mem line).2
  change level plan.rank _ _ = height plan a.frame.proc at eq
  have pos := more.cost
  simp only [choice,yes,↓reduceIte,Move,valid,remaining]
  refine ⟨⟨⟨inOwners cur.mem line,cur.mem⟩,cond,eq ▸ pos,by have now := cur.here; unfold activeAt at now; omega⟩,?_⟩
  simp only [Scheduler.active,Interleaving.hit line] at done
  split at done
  · cases done
    exact .active (Cursor.after cur pos no)
  · simp only [pure_bind] at done
    obtain ⟨site,where_,done⟩ := Result.bind_ok done
    have arms := more.forks where_
    obtain ⟨_,left,done⟩ := Result.bind_ok done
    obtain ⟨_,first,lh⟩ := Result.bind_ok left
    cases lh
    obtain ⟨_,right,done⟩ := Result.bind_ok done
    obtain ⟨_,second,rh⟩ := Result.bind_ok right
    cases rh
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok done
    cases done
    have smaller : activeAt (plan.rank site.left.name 0) (height plan a.frame.proc - 1) := by
      rw [eq] at arms
      have target := arms.1
      right; omega
    exact .joining (fun x y => Cursor.after cur pos (arms.resume x y))
      (.active (Cursor.entry first smaller)) (.active (Cursor.entry second (Or.inl arms.2.1)))

end ViveProofs.Scheduling.Admission.Order
