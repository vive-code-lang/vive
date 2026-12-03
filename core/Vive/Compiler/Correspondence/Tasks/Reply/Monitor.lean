-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Terminal

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

open Scheduler (Activation Task)
open Interleaving (plainCut noGrants)
open Interleaving.Schedule (run)
open Partition (position)

abbrev width (q : CheckedProc) := q.decl.args.length + q.decl.locals.length

/-- Read the complete five-way protocol of a generated dispatcher.
    The output slots include its status and both groups of values. -/
structure Monitor (q : CheckedProc) (pc : Nat) (site : Parallel.Site) (layout : Layout) (ports : List Nat) where
  found : Parallel.site q pc = .ok site
  fallible : q.decl.body[pc]!.totalFork = false
  footer : (edge : Edge) → {n // Path q true ports (layout.expected edge) (edge.pc site) (initial (width q) site edge) n}

def monitor (found : Parallel.site q pc = .ok site) (fallible : q.decl.body[pc]!.totalFork = false)
    (layout : Layout) (ports : List Nat) : Result (Monitor q pc site layout ports) := do
  let check := fun edge => path q true ports (layout.expected edge) (edge.pc site) (initial (width q) site edge)
  let denied ← check .denied
  let both ← check (.joined true true)
  let onlyLeft ← check (.joined true false)
  let onlyRight ← check (.joined false true)
  let neither ← check (.joined false false)
  return ⟨found,fallible,fun
    | .denied => denied
    | .joined true true => both
    | .joined true false => onlyLeft
    | .joined false true => onlyRight
    | .joined false false => neither⟩

def Edge.task (a : Activation) (site : Parallel.Site) (values : Frames) (lb rb : Array System.Row) : Edge → Task
  | .denied => .active a
  | .joined l r => .joining a site plainCut
      (.returned (.returned l values.left) noGrants lb) (.returned (.returned r values.right) noGrants rb)

def Edge.possible (policy : RunPolicy) : Edge → Prop
  | .denied => policy.admitParallel = false
  | .joined .. => True

open Calls (stage)

variable {a : Activation} {edge : Edge}

private theorem transfer (m : Monitor a.frame.proc a.frame.pc site layout ports)
    (held : a.held = noGrants) (possible : edge.possible policy) :
    ∃ banks, Scheduler.step p cfg policy tick w (edge.task a site values lb rb) =
      .ok (.active (stage a banks (edge.pc site) (reassembled values site a.frame.slots edge)),w) := by
  cases edge with
  | denied =>
    have at_ := Interleaving.hit (ParallelReturn.site_calls _ _ _ m.found).2.1
    change policy.admitParallel = false at possible
    simp [Edge.task,Scheduler.step,Scheduler.visit,Scheduler.active,at_,possible,m.fallible]
    exact ⟨a.banks,rfl⟩
  | joined x y =>
    simp only [Edge.task,Scheduler.step,Scheduler.visit,Interleaving.rejoin,bind,Except.bind,pure,Except.pure]
    simp only [stage,position,held,Edge.pc,reassembled]
    exact ⟨_,rfl⟩

/-- Starting at a ready join or a denied gate, the scheduler
    reaches the dispatcher's successful return with the exact
    status and value cells. All ticks lead to the same projection
    and preserve the entire current world. -/
theorem Monitor.reaches (m : Monitor a.frame.proc a.frame.pc site layout ports)
    (held : a.held = noGrants) (possible : edge.possible policy) (size : a.frame.slots.size = width a.frame.proc)
    (clock : ticks.length = (m.footer edge).val) :
    ∃ bs last out, run p cfg policy (edge.task a site values lb rb) w (tick :: ticks) =
        .ok (.active (stage a bs last out),w) ∧
      a.frame.proc.code[last]? = some (.ret true) ∧ out.size = width a.frame.proc ∧ Reports values ports (layout.expected edge) out := by
  obtain ⟨bs,first⟩ := transfer (p := p) (cfg := cfg) (values := values) (lb := lb) (rb := rb) (tick := tick) (w := w)
    m held possible
  obtain ⟨last,out,steps,done,len,outputs⟩ := Path.reaches (a := {a with banks := bs}) (p := p) (cfg := cfg)
    (policy := policy) (w := w) (m.footer edge).property (assembled (v := values) size) clock
  have count : out.size = width a.frame.proc := by
    cases edge <;> simpa [reassembled,Reference.restoreArgs_size,size] using len
  refine ⟨bs,last,out,?_,done,count,outputs⟩
  rw [run,first]
  exact steps

theorem Monitor.replies (m : Monitor a.frame.proc a.frame.pc site layout ports)
    (held : a.held = noGrants) (possible : edge.possible policy) (size : a.frame.slots.size = width a.frame.proc)
    (stack : a.stack = []) (clock : ticks.length = (m.footer edge).val) :
    ∃ bs out, run p cfg policy (edge.task a site values lb rb) w ((first :: ticks) ++ [last]) =
        .ok (.returned (.returned true out) noGrants bs,w) ∧ Reports values ports (layout.expected edge) out := by
  obtain ⟨bs,stop,out,ran,done,_,outputs⟩ := m.reaches (p := p) (cfg := cfg) (values := values) (lb := lb) (rb := rb)
    (tick := first) (w := w) held possible size clock
  have step := returned (a := {a with banks := bs}) (p := p) (cfg := cfg) (policy := policy) (w := w)
    (s := out) (tick := last) stack done
  refine ⟨bs,out,?_,outputs⟩
  rw [Interleaving.Schedule.run_append,ran]
  change Scheduler.step p cfg policy last w (.active (stage a bs stop out)) = _ at step
  simp only [bind,Except.bind,run,step]
  rw [held]

end Vive.Compiler.Correspondence.Tasks.Reply
