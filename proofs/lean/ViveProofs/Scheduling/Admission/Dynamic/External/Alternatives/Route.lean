-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Support
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Route

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Interference.Choices (step Free possible)
variable {r : Interference.Source}

abbrev Scripted (r : Interference.Source) (F : Family α) := Script (host F) r.graph r.cfg r.policy
abbrev Path (r : Interference.Source) (F : Family α) := Chain (possible (offer r F))

theorem transform (path : Chain (Ballots.Moves (boot r F xs) (tape F)) x n y) :
    Path r F (dropState x) n (dropState y) := by
  apply path.map dropState
  rintro a z ⟨i,b,move⟩
  exact ⟨i,(b,a.2.2.headD default),projected a.2.2 move⟩

variable (ok : Support r F)
include ok

theorem realize (past : Seen r F t w) (route : Interference.Choices.Route (offer r F) (point t w) ts x)
    (tail : List α) (rest : Bits) :
    ∃ values b u z, Scripted r F t (w,values) b ts u (z,tail) rest ∧ point u z = x := by
  induction ts generalizing t w with
  | nil => cases route; exact ⟨tail,rest,t,w,.nil,rfl⟩
  | cons i ts ih =>
    cases route with
    | @next _ a _ _ _ _ one more =>
      obtain ⟨u,z,_,hit,loc,rfl⟩ := chosen ok past one
      obtain ⟨xs,src,finish,final_,later,eq⟩ := ih loc more
      obtain ⟨ys,first_⟩ := replay_step (F := F) (g := tape F) (selects F) hit xs
      refine ⟨ys,record i t (fun _ => a.1) src,finish,final_,.cons (recorded.trans first_) ?_,eq⟩
      rwa [consumed]

omit ok in
private theorem normal : Normal (possible (offer r F)) (.done out,x) := by
  rintro _ ⟨_,_,go⟩
  have bad := Move.live go
  cases out <;> contradiction

variable (free : FlexibleRun r F)
include free

/-- On any new order of sufficient length, a suitable
    supplier tape and launch stream give the same physical
    result and full program memory. -/
theorem reroute {x : Store (List α)} (done : Finished (boot r F xs) b ts out x)
    (le : ts.length ≤ ys.length) (tail : List α) (rest : Bits) :
    ∃ values bits, Finished (boot r F values) bits ys out (x.1,rest,tail) := by
  obtain ⟨hs,bs,w,run,mem⟩ := done
  obtain ⟨n,h,_,chain⟩ := Ballots.walk (ok.model xs) run (Session.initial_seen _)
  have path := transform chain
  have size : (ys.take n).length = n := by simp [Nat.min_eq_left (Nat.le_trans h le)]
  rw [←size] at path
  have route := free.route ⟨_,_,seen,rfl⟩ path normal
  obtain ⟨v,b',u,z,actual_,eq⟩ := realize ok seen route tail rest
  obtain ⟨t,m,_⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj eq)
  obtain ⟨ls,rs,rfl⟩ := Confluence.job.done t
  refine ⟨v,b',ls,rs,z,?_,m.trans mem⟩
  rw [←List.take_append_drop n ys]
  exact actual_.append idle

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
