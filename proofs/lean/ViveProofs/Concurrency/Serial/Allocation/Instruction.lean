-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Allocation.Entry

/-! Track bank freshness through actual calls, forks and saved
    continuations. An issuance at entry uses a private row, and
    every resumption enters a checked non-issuing position. -/
namespace ViveProofs.Concurrency.Serial.Allocation
open Vive.Core Reference
open Scheduler (Activation Task World)

open Interleaving (hit)
open Confluence (job thread)

variable {p : Checked} {a : Activation} {w z : World} {t : Task}

private theorem stayed (ok : member ∈ p.procs) (here : Clear member pc) (stack : Stack p ks)
    (same : job t = .live ⟨⟨member,pc,slots⟩,ks⟩) : State p t := by
  cases t <;> try contradiction
  rename_i act
  have eq := Confluence.Job.live.inj same
  have h₁ : act.frame.proc = member := congrArg (·.frame.proc) eq
  have h₂ : act.frame.pc = pc := congrArg (·.frame.pc) eq
  have h₃ : act.stack = ks := congrArg (·.stack) eq
  exact ⟨by rw [h₁]; exact ok, by rw [h₁,h₂]; exact here.cursor, by rw [h₃]; exact stack⟩

private theorem invoke (fit : shape p) (h : Current p a) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y n))
    (prepared : prepareCall a.frame.slots ids ws = .ok (some (args,parents))) (found : Machine.findProc p name = .ok child)
    (ordinary : child.decl.nativeLeaf.isSome = false) (ran : Scheduler.active p {} policy a w = .ok (t,z)) : State p t := by
  have info := permit.call (shape.at fit h.member site).2
  have start := Resolved.call info.2 found
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,prepared,found,ordinary,
    List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure] at ran
  cases part : Scheduler.partition (Capabilities.callCut a.frame.proc a.frame.pc child.decl) a.held <;>
    simp only [Machine.frame,part] at ran
  · contradiction
  rename_i pair
  obtain ⟨_,_⟩ := pair
  cases ran
  refine Current.enter found start rfl rfl rfl (Scheduler.gather_size ..) ?_
  intro k old
  rcases List.mem_cons.mp old with rfl | saved
  · exact ⟨h.member,info.1⟩
  · exact h.stack k saved

private theorem launch (fit : shape p) (h : Current p a) (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (ran : Scheduler.active p {} policy a w = .ok (t,z)) : State p t := by
  simp only [Scheduler.active,hit site] at ran
  split at ran
  · cases ran
    exact ⟨h.member,(permit.edges (shape.at fit h.member site).2).2.cursor,h.stack⟩
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨fork,plan,ran⟩ := Result.bind_ok ran
  obtain ⟨_,left,ran⟩ := Result.bind_ok ran
  obtain ⟨_,right,ran⟩ := Result.bind_ok ran
  obtain ⟨q,qAt,done⟩ := Result.bind_ok left
  obtain ⟨u,uAt,built⟩ := Result.bind_ok right
  cases done
  cases built
  obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
  cases ran
  obtain ⟨_,_,⟨_,l⟩,_,r,f⟩ := ParallelReturn.site_calls _ _ _ plan
  have L := permit.call (shape.at fit h.member l).2
  have R := permit.call (shape.at fit h.member r).2
  have F := permit.call (shape.at fit h.member f).2
  refine ⟨⟨h.member,?_,h.stack⟩,?_,?_⟩
  · intro a b
    cases a <;> cases b <;> first | exact R.1.1 | exact R.1.2 | exact F.1.1 | exact F.1.2
  · exact Current.enter qAt (Resolved.call L.2 qAt) rfl rfl rfl (Scheduler.gather_size ..) (by simp [Stack])
  · exact Current.enter uAt (Resolved.call R.2 uAt) rfl rfl rfl (Scheduler.gather_size ..) (by simp [Stack])

theorem Current.action (fit : shape p) (h : Current p a) (ran : Scheduler.active p {} policy a w = .ok (t,z)) :
    Interference.advance p {} policy (thread a) w.memory = .ok (job t,z.memory) :=
  let pc := getElem?_pos a.frame.proc.code a.frame.pc h.cursor.inside
  Interference.activePermitted pc (shape.fetch fit h.member pc).1 h.cursor.permits ran

/-- A literal assignment preceding an issue keeps all bank epochs. -/
private theorem primed (h : Current p a) (site : a.frame.proc.code[a.frame.pc]? = some ins)
    (future : (prelude a.frame.proc ins).isSome) (ran : Scheduler.active p {} policy a w = .ok (t,z)) :
    State p t := by
  unfold prelude at future
  split at future <;> try contradiction
  rename_i dst value y n
  split at future <;> try contradiction
  rename_i room
  obtain ⟨i,issued⟩ := Option.isSome_iff_exists.mp future
  have current : issue a.frame.proc a.frame.pc = none := by simp [issue,hit site,Scheduler.allocation?]
  have fresh := h.cursor.fresh i (by simp [needed,current,Option.orElse,hit site,prelude,room,issued])
  have cur : Cursor a.frame.proc y a.banks := by
    refine ⟨room,fun j ask => ?_⟩
    simp [needed,issued,Option.orElse] at ask
    rwa [← ask]
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,runOp,readArg,
    bind,Except.bind,pure,Except.pure] at ran
  obtain ⟨rfl,_⟩ := ran
  exact ⟨h.member,cur,h.stack⟩

private theorem direct (fit : shape p) (h : Current p a) (ins : a.frame.proc.code[a.frame.pc]? = some i) (normal : Interference.direct i)
    (ran : Scheduler.active p {} policy a w = .ok (t,z)) : State p t := by
  have project := h.action fit ran
  rw [Interference.agrees (a := thread a) ins normal] at project
  cases go : Machine.advance p policy a.frame a.stack w.memory <;> simp only [thread,go,Except.map] at project
  · contradiction
  have same := congrArg Prod.fst (Except.ok.inj project).symm
  cases InstructionStep.observed go with
  | fault => obtain ⟨_,_,rfl⟩ := Confluence.job.done same; trivial
  | jump site =>
    have edge := (shape.at fit h.member site).2
    exact stayed h.member (of_decide_eq_true edge) h.stack same
  | ret site =>
    cases st : a.stack <;> simp only [st] at same
    · obtain ⟨_,_,rfl⟩ := Confluence.job.done same; trivial
    rename_i k ks
    have caller := h.stack k (by simp [st])
    exact stayed caller.1 (by split <;> first | exact caller.2.1 | exact caller.2.2)
      (fun next member => h.stack next (by rw [st]; exact List.mem_cons_of_mem _ member)) same
  | refused site =>
    exact stayed h.member (permit.edges (shape.at fit h.member site).2).2 h.stack same
  | op site _ =>
    rcases (shape.fetch fit h.member site).2 with allowed | setup
    · have edge := permit.edges allowed
      exact stayed h.member (by split <;> first | exact edge.1 | exact edge.2) h.stack same
    · exact primed h site setup ran
  | call site prepared found regular =>
    exact invoke fit h site prepared (by simp [Machine.findProc,Checked.findProc?_eq,found,pure,Except.pure]) regular ran

theorem Current.moves (fit : shape p) (h : Current p a) (ran : Scheduler.active p {} policy a w = .ok (t,z)) : State p t := by
  have ins := getElem?_pos a.frame.proc.code a.frame.pc h.cursor.inside
  generalize a.frame.proc.code[a.frame.pc]'h.cursor.inside = i at ins
  by_cases simple : Interference.direct i
  · exact direct fit h ins simple ran
  unfold Interference.direct at simple
  split at simple
  · exact launch fit h ins ran
  · simp only [Scheduler.active,hit ins] at ran
    cases ran
    exact ⟨h.member,(permit.edges (shape.at fit h.member ins).2).1.cursor,h.stack⟩
  · contradiction

end ViveProofs.Concurrency.Serial.Allocation
