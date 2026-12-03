-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Spec
import Vive.Compiler.Correspondence.Tasks.Partition.Gate

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

open Scheduler (Activation Task)
open Partition (position)
open Interleaving.Schedule (run)

/-- Follow constant writes through the result projection to its
    final return. A certificate records the number of writes. -/
inductive Path (q : CheckedProc) (tag : Bool) (ports : List Nat) (result : List Atom) :
    Nat → Cells Atom → Nat → Prop where
  | done (at_ : q.code[pc]? = some (.ret tag)) (returns : Matches row ports result) :
    Path q tag ports result pc row 0
  | write (at_ : q.code[pc]? = some (.step (.set dst (.lit k)) y n))
      (cont : Path q tag ports result y (row.set! dst (some (.word k))) len) :
    Path q tag ports result pc row (len+1)

private def follow (q : CheckedProc) (tag : Bool) (ports : List Nat) (expected : List Atom) (pc : Nat)
    (row : Cells Atom) : Nat → Result {k // Path q tag ports expected pc row k}
  | 0 => .error "task result never returns"
  | n+1 => match at_ : q.code[pc]? with
    | some (.ret b) =>
      if h : b = tag ∧ Matches row ports expected then
        .ok ⟨0,.done (h.1 ▸ at_) h.2⟩
      else .error "task result differs from the expected tag or payload"
    | some (.step (.set dst (.lit k)) y _) => do
      let next ← follow q tag ports expected y (row.set! dst (some (.word k))) n
      return ⟨next.val+1,.write at_ next.property⟩
    | _ => .error "expected task result assignment or return"

def path (q : CheckedProc) (tag : Bool) (ports : List Nat) (result : List Atom)
    (pc : Nat) (row : Cells Atom) := follow q tag ports result pc row q.code.size

theorem Path.reaches {a : Activation} {ticks : List Nat} (h : Path a.frame.proc tag ports result pc row len)
    (env : Tracks (Atom.get values) row slots) (clock : ticks.length = len) :
    ∃ last out, run p cfg policy (.active (position a pc slots)) w ticks =
        .ok (.active (position a last out),w) ∧
      a.frame.proc.code[last]? = some (.ret tag) ∧ out.size = slots.size ∧ Reports values ports result out := by
  induction h generalizing slots ticks with
  | done at_ returns =>
    have empty : ticks = [] := List.length_eq_zero_iff.mp clock
    subst ticks
    exact ⟨_,_,rfl,at_,rfl,returns.report env⟩
  | @write pc y cost row dst k n at_ _ ih =>
    cases ticks with
    | nil => cases clock
    | cons tick ticks =>
      have before := Partition.Compute.active (p := p) (cfg := cfg) (policy := policy)
        (a := position a pc slots) (w := w) (op := .set dst (.lit k)) .set at_
        (s := slots.set! dst (Library.word k)) (ok := true) rfl
      obtain ⟨last,out,suffix,done,size,returns⟩ := ih (env.put dst (.word k)) (Nat.succ.inj clock)
      refine ⟨last,out,?_,by assumption,by simpa using size,returns⟩
      simp only [run,Scheduler.step,Scheduler.visit,before,bind,Except.bind]
      exact suffix

theorem returned {a : Activation} (empty : a.stack = []) (done : a.frame.proc.code[pc]? = some (.ret tag)) :
    Scheduler.step p cfg policy tick w (.active (position a pc s)) =
      .ok (.returned (.returned tag s) a.held a.banks,w) := by
  simp [Scheduler.step,Scheduler.visit,Scheduler.active,Scheduler.advanceFrame,position,Interleaving.hit done,done,
    Machine.advance,empty,bind,Except.bind,pure,Except.pure]

theorem Path.returns {a : Activation} {ticks : List Nat} (h : Path a.frame.proc tag ports result pc row len)
    (env : Tracks (Atom.get values) row slots) (clock : ticks.length = len) (empty : a.stack = []) :
    ∃ out, run p cfg policy (.active (position a pc slots)) w (ticks ++ [tick]) =
        .ok (.returned (.returned tag out) a.held a.banks,w) ∧ Reports values ports result out := by
  obtain ⟨last,out,ran,done,_,fields⟩ := h.reaches (p := p) (cfg := cfg) (policy := policy) (w := w) env clock
  refine ⟨out,?_,fields⟩
  rw [Interleaving.Schedule.run_append,ran]
  simp only [bind,Except.bind,run,returned empty done]

end Vive.Compiler.Correspondence.Tasks.Reply
