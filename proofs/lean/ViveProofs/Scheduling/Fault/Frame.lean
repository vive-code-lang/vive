-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Interleaving.Bank
import Vive.Core.Reference.Interleaving.Protocol
import Vive.Core.Reference.Interleaving.Host

/-! The worker that raises a scheduler fault belongs to the same graph
    as the entry. Track membership across saved callers and both arms
    of a split. A provider can report an error or a reply; a terminal
    machine fault is raised at a fault instruction. -/
namespace ViveProofs.Scheduling.Fault
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

def Member (program : Checked) (q : CheckedProc) :=
  program.findProc? q.decl.name = some q

theorem member {program : Checked} (found : program.findProc? name = some q) : Member program q := by
  have src := found
  rw [Checked.findProc?_eq] at src
  have key : q.decl.name = name := by simpa using List.find?_some src
  rwa [Member,key]

def Resolved (p : Checked) (f : Machine.Frame) (stack : List Machine.Continuation) :=
  Member p f.proc ∧ ∀ k ∈ stack, Member p k.caller.proc

/-- The raising worker is a linked procedure at a fault instruction.
    The ordinary machine computes its fault from this live frame and
    stack, disposing of its own slots in the supplied memory. -/
structure Raised (p : Checked) (worker : Activation) (memory : Memory) (msg : String) : Prop where
  resolved : Member p worker.frame.proc
  site : worker.frame.proc.code[worker.frame.pc]? = some .fault
  unwind : ∃ after, ∀ policy, Machine.advance p policy worker.frame worker.stack memory = .ok (.stop (.fault msg) after)

theorem Raised.message (raised : Raised p a mem msg) :
    let loc := (a.frame.proc.decl.body[a.frame.pc]?.map (·.location)).getD a.frame.proc.decl.location
    msg = s!"{loc}: fault in procedure '{a.frame.proc.decl.sourceName}'" := by
  obtain ⟨_,h⟩ := raised.unwind
  have at_ := h {}
  simp only [Machine.advance,raised.site,pure,Except.pure,Except.ok.injEq,Machine.Next.stop.injEq,Machine.Stop.fault.injEq] at at_
  exact at_.1.symm

/-- Each suspended frame belongs to the graph. A terminal fault keeps
    its witness as it propagates out of an enclosing join. -/
inductive Located (p : Checked) (raised : String → Prop) : Task → Prop where
  | active (h : Resolved p a.frame a.stack) : Located p raised (.active a)
  | joining (h : Resolved p a.frame a.stack) (left : Located p raised l) (right : Located p raised r) :
      Located p raised (.joining a site cut l r)
  | done : Located p raised (.returned (.returned ok slots) held banks)
  | fault (site : raised msg) : Located p raised (.returned (.fault msg) held banks)

theorem Located.map {one two : String → Prop} (h : Located p one t) (f : ∀ msg, one msg → two msg) : Located p two t := by
  induction h with
  | active here => exact .active here
  | done => exact .done
  | fault site => exact .fault (f _ site)
  | joining here _ _ l r => exact .joining here l r

private def still (p : Checked) (a : Activation) (m : Memory) : Machine.Next → Prop
  | .next f stack _ => Resolved p f stack
  | .stop (.fault msg) _ => Raised p a m msg
  | _ => True

private theorem machine {a : Activation} (loc : Resolved p a.frame a.stack)
    (ran : Machine.advance p policy a.frame a.stack mem = .ok out) : still p a mem out := by
  cases InstructionStep.observed ran with
  | @fault why after hit =>
    refine ⟨loc.1,hit,after,fun _ => ?_⟩
    simp only [Machine.advance,hit] at ran ⊢
    exact ran
  | jump | op | refused => exact loc
  | ret _ =>
    have stack := loc.2
    cases eq : a.stack with
    | nil => trivial
    | cons k ks =>
      rw [eq,List.forall_mem_cons] at stack
      exact stack
  | call _ _ found _ =>
    rw [←Checked.findProc?_eq] at found
    exact ⟨member found,List.forall_mem_cons.mpr loc⟩

theorem frame {a : Activation} (loc : Resolved p a.frame a.stack)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (next,out)) :
    Located p (Raised p a w.memory) next := by
  unfold Scheduler.advanceFrame at ran
  dsimp only at ran
  cases alloc : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [alloc] at ran
  case' some spec =>
    obtain ⟨i,n,issue⟩ := spec
    split at ran
    · cases ran; exact .active loc
  all_goals
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨next,step,rest⟩ := Result.bind_ok ran
    have item := machine loc step
    cases next with
    | stop stop mem =>
      cases rest
      cases stop with
      | fault => exact .fault item
      | returned => exact .done
    | next f stack mem =>
      simp only [bind,Except.bind,pure,Except.pure] at rest
      repeat' first
        | cases rest; exact .active item
        | split at rest <;> try contradiction

end ViveProofs.Scheduling.Fault
