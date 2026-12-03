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
def Response (xs : List HostInput) (policy : RunPolicy) (r : RunReport) (bs : Array ByteArray) :=
  ∃ slots mem bit out final, Initial c.graph c.body.worker.decl xs slots mem ∧ produces c policy slots mem bit out final ∧
    Reported c.graph c.body.worker.decl (.returned bit out) final r bs

theorem observed_iff :
    (∃ n, runHostObserved input name xs n policy = .ok (r,bs)) ↔ Response c xs policy r bs := by
  simp only [c.prepared.invokes]
  constructor
  · rintro ⟨n,args,m,stop,mem,init,run,result⟩
    rw [Host.ordinary c.serial] at run
    have exec := Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) run
    cases stop with
    | fault why => exact (refusesFault c exec).elim
    | returned ok out =>
      refine ⟨args,m,ok,c.body.source.publicSlots name out,mem,init,?_,(report c.projection).mpr result⟩
      exact (emitted_iff c init).mpr ⟨out,exec,rfl⟩
  · rintro ⟨args,m,ok,out,mem,init,ran,result⟩
    obtain ⟨ret,exec,rfl⟩ := (emitted_iff c init).mp ran
    obtain ⟨_,n,run⟩ := Provider.Execution.closed exec
    refine ⟨n,args,m,.returned ok ret,mem,init,?_,(report c.projection).mp result⟩
    rw [Host.ordinary c.serial]; exact run

end ViveProofs.Scheduling.Lexical.Host.Owned
