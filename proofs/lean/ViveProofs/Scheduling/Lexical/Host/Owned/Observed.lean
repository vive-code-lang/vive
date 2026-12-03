-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Owned.Certificate
import ViveProofs.Diagnostics.Fault

namespace ViveProofs.Scheduling.Lexical.Host.Owned
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned (External)
open Vive.Compiler.Correspondence.Lexical.Owned.Exact (Produces Emits replies)
open ViveProofs.HostEntry (Initial Reported)

variable (c : Certificate catalog input name)

private theorem refusesFault (ran : Provider.Execution c.graph policy oracle (Machine.frame c.body.worker args) []
    m s (.fault msg) n k) : False := by
  obtain ⟨f,_,_,fault,_⟩ := Diagnostics.fault_iff.mp ran
  have found := Diagnostics.reached_worker c.prepared.resolved fault.reached
  rw [Checked.findProc?_eq] at found
  have exits := c.exits _ (List.mem_of_find?_eq_some found)
  have instruction : Instr.fault ∈ f.proc.code.toList := by
    apply List.mem_of_getElem? (i := f.pc)
    simpa using fault.instruction
  exact Bool.false_ne_true (List.all_eq_true.mp exits .fault instruction)

namespace Caller
variable (c : Caller catalog input name)

/-- Owned source actions include release, requests and replies.
    The raw operations they call execute in the graph expanded
    from the original checked declarations. -/
def produces (policy : RunPolicy) (args : Slots) (m : Memory) (ok : Bool) (out : Slots) (final : Memory) :=
  Produces c.body.source (replies c.body.source.contracts (External c.original.meaning policy Provider.closed))
    name args m () ok out final ()

private theorem emitted_iff (early : Initial c.graph c.body.worker.decl xs args mem) :
    produces c policy args mem ok out final ↔
      Emits c.body.source name c.graph policy Provider.closed c.body.worker args mem () ok out final () := by
  unfold produces
  rw [external_eq c.original c.left c.right]
  exact c.body.emits_iff (early.typed c.products c.body.original.typed c.body.original.selected) (Provider.closed_supplies _ _)

/-- The header and literal pool specify input and output transport.
    The returned frame includes exactly the public ownership roles. -/
def Returned (xs : List HostInput) (policy : RunPolicy) (r : RunReport) (bs : Array ByteArray) :=
  ∃ slots mem bit out final, Initial c.graph c.body.worker.decl xs slots mem ∧ produces c policy slots mem bit out final ∧
    Reported c.graph c.body.worker.decl (.returned bit out) final r bs

abbrev Failure := Slots → Memory → String → Memory → Prop

def Exceptional (failure : Failure) (xs : List HostInput) (r : RunReport) (bs : Array ByteArray) :=
  ∃ args m msg n, Initial c.graph c.body.worker.decl xs args m ∧ failure args m msg n ∧
    Reported c.graph c.body.worker.decl (.fault msg) n r bs

private theorem executes (c : Caller catalog input name) :
    (∃ n, runHostObserved input name xs n policy = .ok (r,bs)) ↔
      ∃ args m stop n, Initial c.graph c.body.worker.decl xs args m ∧
        Provider.Execution c.graph policy Provider.closed (Machine.frame c.body.worker args) [] m () stop n () ∧
          Reported c.graph c.body.worker.decl stop n r bs := by
  simp only [c.prepared.invokes]
  constructor
  · rintro ⟨n,args,m,stop,mem,init,run,result⟩
    rw [Host.ordinary c.serial] at run
    exact ⟨args,m,stop,mem,init,Provider.Execution.of_exec run,result⟩
  · rintro ⟨args,m,stop,mem,init,exec,result⟩
    obtain ⟨_,n,run⟩ := Provider.Execution.closed exec
    exact ⟨n,args,m,stop,mem,init,by rwa [Host.ordinary c.serial],result⟩

theorem outcomes {failure : Failure}
    (faults : ∀ args m msg n, Initial c.graph c.body.worker.decl xs args m →
      (failure args m msg n ↔ Provider.Execution c.graph policy Provider.closed (Machine.frame c.body.worker args) [] m () (.fault msg) n ())) :
    (∃ n, runHostObserved input name xs n policy = .ok (r,bs)) ↔ Returned c xs policy r bs ∨ Exceptional c failure xs r bs := by
  rw [executes c]
  constructor
  · rintro ⟨args,m,stop,mem,init,exec,result⟩
    cases stop with
    | fault msg => exact .inr ⟨args,m,msg,mem,init,(faults _ _ _ _ init).mpr exec,result⟩
    | returned ok out =>
      left
      refine ⟨args,m,ok,c.body.source.publicSlots name out,mem,init,?_,(report c.projection).mpr result⟩
      exact (emitted_iff c init).mpr ⟨out,exec,rfl⟩
  · rintro (⟨args,m,ok,out,mem,init,ran,result⟩ | ⟨args,m,msg,n,init,ran,seen⟩)
    · obtain ⟨ret,exec,rfl⟩ := (emitted_iff c init).mp ran
      exact ⟨args,m,.returned ok ret,mem,init,exec,(report c.projection).mp result⟩
    · exact ⟨args,m,.fault msg,n,init,(faults _ _ _ _ init).mp ran,seen⟩

end Caller

abbrev produces (c : Certificate catalog input name) := c.toCaller.produces
abbrev Response (c : Certificate catalog input name) := c.toCaller.Returned

theorem observed_iff :
    (∃ n, runHostObserved input name xs n policy = .ok (r,bs)) ↔ Response c xs policy r bs := by
  rw [c.toCaller.outcomes (failure := fun _ _ _ _ => False) (fun _ _ _ _ _ => ⟨False.elim,refusesFault c⟩)]
  simp [Caller.Exceptional,Response]

end ViveProofs.Scheduling.Lexical.Host.Owned
