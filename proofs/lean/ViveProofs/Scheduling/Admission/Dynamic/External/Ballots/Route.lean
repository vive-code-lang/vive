-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.View

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}
open Interference.Choices (Free PairState possible step Route)

abbrev Moves (e : Session σ) (poll : Poller σ) := possible (family e poll)
abbrev Movable (e : Session σ) (poll : Poller σ) := Free (family e poll) (Located e)

variable (model : Model e poll)
include model

theorem walk (run : e.follows t s bits ts u z rest) (loc : e.Seen t s) :
    ∃ n ≤ ts.length, (phase u = .live → n = ts.length) ∧ Chain (Moves e poll) (view t s) n (view u z) := by
  induction run with
  | nil => exact ⟨0,by simp,fun _ => rfl,.stop⟩
  | @cons i w t b first_ state ts task final_ r one tail ih =>
    by_cases live : phase t = .live
    · obtain ⟨n,le,len,path⟩ := ih (loc.after one)
      exact ⟨n+1,Nat.succ_le_succ le,fun h => congrArg Nat.succ (len h),.next ⟨i,b 0,forward model loc live one⟩ path⟩
    · cases t <;> try contradiction
      cases Script.unique (Script.cons one tail) idle
      exact ⟨0,Nat.zero_le _,fun h => (live h).elim,.stop⟩

theorem realize (loc : e.Seen t s) (path : Interference.Choices.Route (family e poll) (view t s) ts x) (rest : Bits) :
    ∃ b u z, e.follows t s b ts u z rest ∧ view u z = x := by
  induction ts generalizing t s with
  | nil => cases path; exact ⟨rest,t,s,.nil,rfl⟩
  | cons i ts ih =>
    cases path with
    | @next _ a _ _ _ _ one tail =>
      obtain ⟨u,z,step_,rfl⟩ := actual model loc one
      obtain ⟨r,finish,y,run,eq⟩ := ih (loc.after step_) tail
      refine ⟨record i t (fun _ => a) r,finish,y,.cons (recorded.trans step_) ?_,eq⟩
      rwa [consumed]

omit model in
theorem terminal : Normal (Moves e poll) (.done out,x) := by
  rintro _ ⟨_,_,go⟩
  have live := Move.live go
  cases out <;> contradiction

/-- Change the selector order of a completed hosted run,
    reassigning the choices to the visits in their new order.
    The physical output, full memory and supplier state agree. -/
theorem reroute (free : Movable e poll) {x : Store σ} (done : Finished e bits ts out x)
    {order : List Nat} (le : ts.length ≤ order.length) (rest : Bits) :
    ∃ b, Finished e b order out (x.1,rest,x.2.2) := by
  obtain ⟨hs,bs,w,run,mem⟩ := done
  obtain ⟨n,h,_,chain⟩ := walk model run e.initial_seen
  have size : (order.take n).length = n := by simp [Nat.min_eq_left (Nat.le_trans h le)]
  rw [←size] at chain
  have path := free.route ⟨_,_,e.initial_seen,rfl⟩ chain terminal
  obtain ⟨b,u,⟨w',h'⟩,path_,eq⟩ := realize model e.initial_seen path rest
  obtain ⟨task,memory,host⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj eq)
  obtain ⟨ls,rs,rfl⟩ := Confluence.job.done task
  change h' = x.2.2 at host
  subst h'
  refine ⟨b,ls,rs,w',?_,memory.trans mem⟩
  rw [←List.take_append_drop n order]
  exact path_.append idle

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
