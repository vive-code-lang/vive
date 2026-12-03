-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Part
import Vive.Compiler.Correspondence.Tasks.Reply.Terminal

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation Task)
open Partition (Compute position)

/-- Only resolved native calls can divert an active frame to the
    provider driver. The generated task adapters use plain calls. -/
def localOp (p : Checked) : Instr → Prop
  | .step (.call name ..) .. => Nonempty (Interleaving.Body p name)
  | _ => True

private theorem not_external {a : Activation} (scope : localOp p ins)
    (at_ : a.frame.proc.code[a.frame.pc]? = some ins)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name types args windows) y n))
    (found : Machine.findProc p name = .ok f) (native : f.decl.nativeLeaf = some leaf) : False := by
  cases at_.symm.trans site
  obtain ⟨⟨worker,same,plain⟩⟩ := scope
  cases found.symm.trans same
  simp [native] at plain

theorem Active.localOp (h : Active p a w t v) (at_ : a.frame.proc.code[a.frame.pc]? = some ins)
    (plain : History.localOp p ins) : ∃ cfg policy, Scheduler.active p cfg policy a w = .ok (t,v) := by
  cases h with
  | ran ok => exact ⟨_,_,ok⟩
  | supplied event =>
    cases event with
    | ordinary ok => exact ⟨_,_,ok⟩
    | waiting site _ found native _ | returned site _ found native _ =>
      exact (not_external plain at_ site found native).elim

theorem Part.ordinary (h : Part p path log (.active a) finish) (at_ : a.frame.proc.code[a.frame.pc]? = some ins)
    (plain : localOp p ins) :
    ∃ cfg policy w t v, Scheduler.active p cfg policy a w = .ok (t,v) ∧
      (⟨path,.active a,t,w,v⟩ : Stamp) ∈ log ∧ Part p path log t finish := by
  obtain ⟨w,t,v,ran,seen,next⟩ := h.frame
  obtain ⟨cfg,policy,step⟩ := ran.localOp at_ plain
  exact ⟨cfg,policy,w,t,v,step,seen,next⟩

theorem Part.forced (h : Part p path log (.active a) finish) (at_ : a.frame.proc.code[a.frame.pc]? = some ins)
    (plain : localOp p ins) (step : ∀ cfg policy w, Scheduler.active p cfg policy a w = .ok (next,w)) :
    Part p path log next finish := by
  obtain ⟨_,_,_,_,_,ok,_,part⟩ := h.ordinary at_ plain
  rw [step] at ok
  cases ok
  exact part

theorem Part.compute (h : Part p path log (.active a) finish) (op_ : Compute op)
    (at_ : a.frame.proc.code[a.frame.pc]? = some (.step op yes no))
    (run_ : ∀ policy mem, runOp policy a.frame.slots mem op = .ok ⟨flag,out,mem⟩) :
    Part p path log (.active (position a (if flag then yes else no) out)) finish :=
  h.forced at_ (by cases op_ <;> trivial) (fun _ pol _ => op_.active at_ (run_ pol _))

theorem Part.terminal (h : Part p path log (.active a) finish) (empty : a.stack = [])
    (done : a.frame.proc.code[a.frame.pc]? = some (.ret ok)) :
    finish.ok = ok ∧ finish.slots = a.frame.slots := by
  have visited := h.forced done True.intro (next := .returned (.returned ok a.frame.slots) a.held a.banks)
    (fun cfg policy w => Reply.returned (a := a) (s := a.frame.slots) (cfg := cfg) (policy := policy) (tick := 0) (w := w) empty done)
  exact Machine.Stop.returned.inj (Task.returned.inj visited.finished).1

end Vive.Compiler.Correspondence.Tasks.History
