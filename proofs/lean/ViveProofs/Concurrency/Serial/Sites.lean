-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Invocation
import ViveProofs.Concurrency.Interference.Action

/-! Replayable dispatch sites have two recognized calls. A mandatory
    fork has the same serial entry on both launch edges. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine

def legal : CheckedProc → Nat → Bool := fun q pc =>
  match q.code[pc]? with
  | some (.step .joinStart y n) =>
      (Parallel.site q pc).isOk && Interleaving.serialGate q.decl.body[pc]!.totalFork y n
  | some (.step .choice ..) | some .fault => false
  | _ => true

def replayable (p : Checked) := p.procs.all fun q => (List.range q.code.size).all (legal q)

theorem replayable.site {q : CheckedProc} {pc : Nat} (ok : replayable p) (member : q ∈ p.procs) (hit : q.code[pc]? = some ins) :
    legal q pc :=
  List.all_eq_true.mp (List.all_eq_true.mp ok q member) pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1)

theorem replayable.fork {q : CheckedProc} {pc : Nat} (ok : replayable p) (member : q ∈ p.procs)
    (hit : q.code[pc]? = some (.step .joinStart y n)) :
    ∃ site, Parallel.site q pc = .ok site ∧ Interleaving.serialGate q.decl.body[pc]!.totalFork y n := by
  have h := replayable.site ok member hit
  simp only [legal,hit,Bool.and_eq_true] at h
  cases e : Parallel.site q pc with
  | error _ => simp [e,Except.isOk,Except.toBool] at h
  | ok _ => exact ⟨_,rfl,h.2⟩

def Known (p : Checked) (f : Frame) (stack : List Continuation) :=
  f.proc ∈ p.procs ∧ ∀ k ∈ stack, k.caller.proc ∈ p.procs

private def Admitted (p : Checked) : Next → Prop
  | .next f stack _ => Known p f stack
  | .stop (.returned ..) _ => True
  | .stop (.fault _) _ => False

private theorem Known.follow {f : Frame} (before : Known p f stack) (ok : replayable p) (h : Machine.advance p policy f stack m = .ok out) :
    Admitted p out := by
  cases InstructionStep.observed h with
  | fault site => have g := replayable.site ok before.1 site; simp [legal,site] at g
  | jump | refused | op => exact before
  | call _ _ found _ =>
    refine ⟨List.mem_of_find?_eq_some found,?_⟩
    intro k member
    rcases List.mem_cons.mp member with rfl | member
    · exact before.1
    · exact before.2 _ member
  | ret =>
    cases stack with
    | nil => trivial
    | cons k rest => exact ⟨before.2 k List.mem_cons_self,fun i h => before.2 i (List.mem_cons_of_mem k h)⟩

theorem Known.next (before : Known p f stack) (ok : replayable p)
    (h : Machine.advance p policy f stack m = .ok (.next g ks z)) : Known p g ks := before.follow ok h

theorem Known.entry (found : Machine.findProc p name = .ok q) : Known p (frame q args) [] :=
  ⟨List.mem_of_find?_eq_some (Interleaving.procedure found),by simp⟩

theorem returns (ok : replayable p) (before : Known p f stack) (ran : exec p policy fuel f stack m = .ok (result_,v)) :
    ∃ tag slots, result_ = .returned tag slots := by
  induction fuel generalizing f stack m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨u,step,rest⟩ := Result.bind_ok ran
    have good := before.follow ok step
    cases u with
    | next => exact ih good rest
    | stop res _ =>
      cases rest
      cases result_
      · exact ⟨_,_,rfl⟩
      · contradiction

end ViveProofs.Concurrency.Serial
