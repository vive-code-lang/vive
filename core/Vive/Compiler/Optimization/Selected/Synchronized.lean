-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Selected.Dispatch
import Vive.Compiler.Optimization.Scheduled
import Vive.Compiler.Correspondence.Scheduling.Execute

/-! Extract the public observation from equivalent scheduler
reports. The actual dispatch initializes each graph with the grants
described by its own entry. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference
open FrameOccupancy.Composition (Inputs)
open Banks (scheduled grantsFor)
variable {p q : Checked} {a b : CheckedProc} {args : Slots} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {mem : Memory}
open Correspondence

def mapped (n : Nat) (out : Scheduler.Outcome) := response n (Banks.data out)

theorem completed (pick : scheduled p) :
    Runs p a args cfg policy mem out ↔
      ∃ fuel, (Scheduler.execute p a args (grantsFor a) cfg policy fuel mem).toOption.map (mapped a.decl.args.length) = some out := by
  constructor
  · rintro ⟨_,done,rfl⟩
    obtain ⟨n,_,ran,rfl⟩ := (schedule pick).mp done
    exact ⟨n,by rw [ran]; rfl⟩
  · rintro ⟨n,ran⟩
    cases h : Scheduler.execute p a args (grantsFor a) cfg policy n mem <;>
      simp only [h,Except.toOption,Option.map] at ran <;> cases ran
    exact ⟨_,(schedule pick).mpr ⟨n,_,h,rfl⟩,rfl⟩

private theorem agree {x y : Core.Result Scheduler.Outcome}
    (h : x.toOption.map Banks.result = y.toOption.map Banks.result) :
    x.toOption.map (mapped n) = y.toOption.map (mapped n) := by
  cases x <;> cases y <;> try contradiction
  · rfl
  · obtain ⟨stop,fields⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨memory,_⟩ := Prod.mk.inj fields
    simp [mapped,Banks.data,stop,memory,Except.toOption]

theorem fromProjection (c : Scheduled.Certificate p q root) : Pair p q c.worker.before c.worker.after := by
  intro args inputs cfg policy mem out
  rw [completed c.original,completed c.prepared]
  simp only [c.worker.body.layout.1.1,grantsFor,c.worker.body.layout.1.2.2.2.1,agree (c.clock inputs _)]

private theorem observe {x y : Core.Result Scheduler.Outcome}
    (h : x.map Scheduling.output = y.map Scheduling.output) :
    x.toOption.map (mapped n) = y.toOption.map (mapped n) := by
  cases x <;> cases y <;> try contradiction
  · rfl
  · obtain ⟨stop,mem,_⟩ := Scheduling.Output.mk.inj (Except.ok.inj h)
    simp [mapped,response,Banks.data,observed_eq,stop,mem,Except.toOption]

theorem fromClock (c : Scheduling.Certificate p q root) (left : p.findProc? root = some a)
    (right : q.findProc? root = some b) (picked : scheduled p) (built : scheduled q) : Pair p q a b := by
  intro args _ cfg policy mem out
  rw [completed picked,completed built]
  have layout := (c.root left right).header
  simp only [layout.1.1,grantsFor,layout.capabilities,observe (Scheduling.execute c left right)]

end Vive.Compiler.Optimization.Selected
