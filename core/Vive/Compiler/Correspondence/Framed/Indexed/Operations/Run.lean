-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Code
import Vive.Compiler.Correspondence.Framed.Indexed.Progress

/-! Reach the consuming instruction in the same concrete activation.
    Its source and physical operands give the identical primitive
    effect in this state. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Operations
open Core Reference
open Core.Reference.Machine (Span)
open Frame.Order.Serial (Entry Stack Visit)

structure Execution (σ : Type) where
  visit : Visit σ
  steps : Nat
  cmd : Command
  out : Reference.Effect

def Execution.next (run : Execution σ) (q : CheckedProc) : Machine.Frame :=
  ⟨q,if run.out.ok then run.cmd.yes else run.cmd.no,run.out.slots⟩

structure Performed (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) (key : Nat) (want : Op) (run : Execution σ) : Prop where
  order : start.events <+: run.visit.events
  host : run.visit.host = start.host
  prepare : Span p.graph policy run.steps (.next ⟨worker.proc,start.pc,start.slots⟩ ks start.mem)
    (.next ⟨worker.proc,run.visit.pc,run.visit.slots⟩ ks run.visit.mem)
  here : run.visit.here p policy oracle worker key
  site : Site p worker.proc run.visit.pc want run.cmd
  physical : runOp policy run.visit.slots run.visit.mem run.cmd.op = .ok run.out
  source : runOp policy run.visit.slots run.visit.mem want = .ok run.out

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {at_ : Visit σ} {run : Execution σ}

theorem Enabled.performed (valid : Enabled p worker.proc key want) (typed : Typed p.graph policy oracle root)
    (saved : Stack p.graph policy oracle root worker ks) (now : at_.here p policy oracle worker key) :
    ∃ run, Performed p policy oracle worker ks at_ key want run := by
  obtain ⟨pc,s,m,log,n,⟨c,site⟩,pref,span,here⟩ := (valid _ now.reached).reaches typed saved now
  have cur := typed.current saved here.active
  obtain ⟨_,fits⟩ := cur.slots
  obtain ⟨out,ran⟩ := fits.runs (policy:=policy) (mem:=m) (site.ready (fits.realizes.size_eq.trans cur.width))
  have held := Frame.Homes.knowledge (here.active.actual.size.symm.trans cur.width) here.active.actual.visit
  exact ⟨⟨⟨pc,s,log,m,at_.host⟩,n,c,out⟩,pref,rfl,span,here,site,ran,Frame.Homes.same_effect site.same held ran⟩

theorem Performed.step (performed : Performed p policy oracle worker ks at_ key want run) :
    Machine.advance p.graph policy ⟨worker.proc,run.visit.pc,run.visit.slots⟩ ks run.visit.mem =
      .ok (.next (run.next worker.proc) ks run.out.mem) :=
  Frame.Order.proceed (f:=⟨worker.proc,run.visit.pc,run.visit.slots⟩) performed.site.step performed.physical

end Vive.Compiler.Correspondence.Framed.Indexed.Operations
