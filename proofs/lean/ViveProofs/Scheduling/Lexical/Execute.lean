-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Outcome
import ViveProofs.Scheduling.Lexical.Inputs
import Vive.Core.Reference.Interleaving.Execute

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (resultWidth Packet Encoding)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)

/-- Supply the grants from the selected entry's descriptor. -/
def executes (p : Checked) (q : CheckedProc) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory)
    (value : Option Packet) (final : Memory) (layout := Encoding.packet) :=
  aligned q xs ∧ ∃ n slots out,
    Scheduler.execute p q (arguments q xs) (Runnable.grants q) cfg policy n mem = .ok out ∧
      out.stop = .returned (layout.flag value) slots ∧ out.memory = final ∧ layout.exposed xs.length (resultWidth q) value slots ∧ returned xs slots

private theorem scheduled (h : executes p q cfg policy xs mem v final layout) : emits p q cfg policy xs mem v final layout := by
  obtain ⟨args,n,slots,out,run,stop,memory,outcome⟩ := h
  obtain ⟨result,held,banks,w,r,rfl⟩ := Schedule.executed_iff.mp run
  change result = _ at stop
  subst result
  exact ⟨args,List.range n,slots,held,banks,w,r,memory,outcome⟩

def invokes (p : Checked) (q : CheckedProc) (policy : RunPolicy) (xs : Actuals) (mem : Memory)
    (value : Option Packet) (final : Memory) (layout := Encoding.packet) :=
  aligned q xs ∧ ∃ n slots, Scheduler.callable p q (arguments q xs) policy n mem =
    .ok (.returned (layout.flag value) slots,final) ∧ layout.exposed xs.length (resultWidth q) value slots ∧ returned xs slots

theorem Host.ordinary (h : graph.procs.any Capabilities.usesSchedule = false) :
    Scheduler.callable graph q slots policy n m = Machine.exec graph policy n (Machine.frame q slots) [] m := by
  simp only [Scheduler.callable,Scheduler.Engine.run,h,Bool.false_eq_true,↓reduceIte]
  cases Machine.exec graph policy n (Machine.frame q slots) [] m <;> rfl

namespace Certificate
variable (c : Certificate src p name target denials nominal layout)

/-- ABI alignment follows from either side of the equivalence.
    Read-only workers allow every initial memory. -/
theorem all_schedules (m : c.assumptions xs mem) :
    (src.serial policy denials).produces name xs mem value final ↔ emits p c.proc cfg policy xs mem value final layout := by
  constructor
  · intro h
    exact (c.emits_iff (c.accepts (alignment c.lexical h) m)).mp h
  · intro h
    exact (c.emits_iff (c.accepts h.1 m)).mpr h

theorem executes_iff (m : c.assumptions xs mem) :
    (src.serial policy denials).produces name xs mem value final ↔ executes p c.proc cfg policy xs mem value final layout := by
  constructor
  · intro h
    have align := (alignment c.lexical h)
    obtain ⟨n,slots,value_,restore,run⟩ := c.duration (cfg := cfg) (c.accepts align m) h
    obtain ⟨held,banks,w,r,memory⟩ := (run (List.range n)).2 (by simp)
    exact ⟨align,n,slots,_,Schedule.executed_iff.mpr ⟨_,held,banks,w,r,rfl⟩,rfl,memory,value_,restore⟩
  · exact fun h => (c.all_schedules m).mpr (scheduled h)

theorem callableRoot_iff (m : c.assumptions xs mem) (allowed : p.procs.any Capabilities.usesSchedule → Capabilities.checkCallableRoot p c.proc.decl.name = .ok ()) :
    (src.serial policy denials).produces name xs mem value final ↔ invokes p c.proc policy xs mem value final layout := by
  cases route : p.procs.any Capabilities.usesSchedule
  · rw [serial_iff c.lexical (requirements.mp m).1]
    unfold invokes
    simp only [Host.ordinary route]
    rfl
  · rw [c.executes_iff (cfg := {}) m]
    constructor
    · rintro ⟨align,n,slots,out,run,stop,memory,outputs⟩
      refine ⟨align,n,slots,?_,outputs⟩
      unfold Runnable.grants at run
      simp [Scheduler.callable,route,allowed route,Scheduler.Engine.run,run,stop,memory,bind,pure,Except.bind,Except.pure]
    · rintro ⟨align,n,slots,run,outputs⟩
      simp only [Scheduler.callable,route,↓reduceIte,allowed route,Scheduler.Engine.run,bind,Except.bind] at run
      cases exec : Scheduler.execute p c.proc (arguments c.proc xs) (Runnable.grants c.proc) {} policy n mem with
      | error why =>
        unfold Runnable.grants at exec
        simp [exec,pure,Except.pure] at run
      | ok out =>
        refine ⟨align,n,slots,out,exec,?_,?_,outputs⟩ <;>
          unfold Runnable.grants at exec <;> simp [exec,pure,Except.pure] at run
        · exact run.1
        · exact run.2

theorem callable_iff (m : c.assumptions xs mem) (allowed : p.procs.any Capabilities.usesSchedule → Capabilities.checkCallable p = .ok ()) :
    (src.serial policy denials).produces name xs mem value final ↔ invokes p c.proc policy xs mem value final layout := by
  exact c.callableRoot_iff m (fun route => Capabilities.checkCallableRoot_valid (allowed route))

end Certificate

end ViveProofs.Scheduling.Lexical
