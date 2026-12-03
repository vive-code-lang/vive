-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Frames
import ViveProofs.Scheduling.Admission.Host
import Vive.Compiler.Correspondence.Tasks.History.Turns

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Scheduler (Task Activation)
open Vive.Compiler.Correspondence.Tasks.History (Stamp)

abbrev Vote := CheckedProc × Bool

def choice (a : Activation) (t : Task) (watch : Watch := every) : Option Vote :=
  if gate a && watch (a.frame.proc.decl.name,a.frame.pc) then some (a.frame.proc,issued t) else none

def ballot (s : Stamp) (watch : Watch := every) :=
  match s.before with
  | .active a => choice a s.after watch
  | _ => none

abbrev height (plan : Plan p watch) (q : CheckedProc) := level plan.rank q 0

def eligible (plan : Plan p watch) (bound : Nat) (q : CheckedProc) :=
  (q.decl.name ∈ owners p ∧ q ∈ p.procs) ∧ conditional q ∧ 0 < height plan q ∧ height plan q = bound

def valid (plan : Plan p watch) (bound : Nat) : Option Vote → Prop
  | none => True
  | some (q,_) => eligible plan bound q

def remaining (plan : Plan p watch) (bound : Nat) : Option Vote → Nat
  | none => bound
  | some (q,ok) => if ok then height plan q - 1 else 0

theorem valid.empty (v : valid plan 0 vote) : vote = none := by
  cases vote with
  | none => rfl
  | some a =>
    obtain ⟨_,_⟩ := a
    obtain ⟨_,_,pos,le⟩ := v
    omega

def Move (plan : Plan p watch) (n : Nat) (t : Task) (vote : Option Vote) :=
  valid plan n vote ∧ Bounded plan (remaining plan n vote) t

variable {plan : Plan p watch} {a : Activation}

private theorem enabled (cur : Focus plan a.frame a.stack limit)
    (line : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (observe : watch (a.frame.proc.decl.name,a.frame.pc)) :
    eligible plan limit a.frame.proc ∧ level plan.rank a.frame.proc a.frame.pc = height plan a.frame.proc ∧
      within plan.rank a.frame.proc n 0 ∧ starts plan.rank a.frame.proc a.frame.pc := by
  have ok := (plan.rule cur.mem line).2
  simp only [crossing,observe,↓reduceIte] at ok
  obtain ⟨cond,eq,no,more⟩ := ok
  change level plan.rank _ _ = height plan a.frame.proc at eq
  have pos := more.cost
  have now := cur.here
  exact ⟨⟨⟨inOwners cur.mem line,cur.mem⟩,cond,eq ▸ pos,by unfold activeAt at now; omega⟩,eq,no,more⟩

private theorem passing (cur : Focus plan a.frame a.stack limit)
    (line : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (skip : watch (a.frame.proc.decl.name,a.frame.pc) = false) :
    within plan.rank a.frame.proc n (level plan.rank a.frame.proc a.frame.pc) ∧ passes plan.rank a.frame.proc a.frame.pc := by
  simpa [crossing,skip] using (plan.rule cur.mem line).2

theorem launched (cur : Focus plan a.frame a.stack limit) (yes : gate a)
    (done : Scheduler.active p cfg policy a w = .ok (t,v)) : Move plan limit t (choice a t watch) := by
  obtain ⟨_,_,line⟩ := instruction yes
  simp only [Scheduler.active,Interleaving.hit line] at done
  split at done
  · cases done
    cases track : watch (a.frame.proc.decl.name,a.frame.pc) <;>
      simp only [choice,yes,track,Bool.true_and,↓reduceIte,Bool.false_eq_true]
    · exact ⟨True.intro,.active (Cursor.go cur (passing cur line track).1)⟩
    · obtain ⟨ok,_,no,more⟩ := enabled cur line track
      exact ⟨ok,.active (Cursor.after cur more.cost no)⟩
  · simp only [pure_bind] at done
    obtain ⟨site,where_,done⟩ := Result.bind_ok done
    obtain ⟨_,left,done⟩ := Result.bind_ok done
    obtain ⟨_,first,lh⟩ := Result.bind_ok left
    cases lh
    obtain ⟨_,right,done⟩ := Result.bind_ok done
    obtain ⟨_,second,rh⟩ := Result.bind_ok right
    cases rh
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok done
    cases done
    cases track : watch (a.frame.proc.decl.name,a.frame.pc) <;>
      simp only [choice,yes,track,Bool.true_and,↓reduceIte,Bool.false_eq_true]
    · refine ⟨True.intro,?_⟩
      rcases (passing cur line track).2.forks where_ with ⟨l,r,parent⟩ | ⟨pos,parent,arms⟩
      · exact .parked (fun x y => Cursor.go cur (parent.resume x y))
          (.active (Cursor.entry first (Or.inl l))) (.active (Cursor.entry second (Or.inl r)))
      · have saved := fun x y => Cursor.after cur pos (parent.resume x y)
        rcases arms with ⟨l,r⟩ | ⟨l,r⟩
        · exact .joining saved (.active (Cursor.entry first (l.symm ▸ cur.here))) (.active (Cursor.entry second (Or.inl r)))
        · exact .right saved (.active (Cursor.entry first (Or.inl l))) (.active (Cursor.entry second (r.symm ▸ cur.here)))
    · obtain ⟨ok,eq,_,more⟩ := enabled cur line track
      have arms := more.forks where_
      have smaller : activeAt (plan.rank site.left.name 0) (height plan a.frame.proc - 1) := by
        have target := arms.1
        right; omega
      exact ⟨ok,.joining (fun x y => Cursor.after cur more.cost (arms.resume x y))
        (.active (Cursor.entry first smaller)) (.active (Cursor.entry second (Or.inl arms.2.1)))⟩

end ViveProofs.Scheduling.Admission.Order
