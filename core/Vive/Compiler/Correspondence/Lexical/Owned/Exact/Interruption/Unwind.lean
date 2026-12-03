-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Suspension

/-!
# Exact unwind after a supplied fault

Every explicit fault has an origin in an opaque local worker.
Its message and host state cross the caller boundary intact. The
source prefix identifies the caller stack and the pending
arguments at each level. The final memory is the supplier's
memory after releasing the saved callers in stack order.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def SuppliedFault (p : Program) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (origin : Origin σ) (why : String) :=
  ∃ name q, origin.target = .procedure name ∧ p.definition name = none ∧ Machine.findProc g name = .ok q ∧
    q.decl.nativeLeaf.isSome = false ∧
    Provider.Execution g policy oracle (Machine.frame q origin.actual) [] origin.focus.mem origin.focus.host
      (.fault why) origin.mem origin.host

theorem Observed.supplier (cut : Observed p ctx a events origin) (eq : origin.cause = .fault why) :
    SuppliedFault p g ctx.policy ctx.oracle origin why := by
  obtain ⟨name,proc,ext,issue⟩ := cut.2.fault eq
  cases issue with
  | worker found local_ run => exact ⟨name,_,proc,ext,found,local_,Interrupted.fault_iff.mp run⟩

structure Unwind (p : Program) (ctx : Session g σ) (a : Location σ) (events : List (Event σ))
    (origin : Origin σ) (ks : Stack) (why : String) : Prop where
  cut : Observed p ctx (a.expose p) events origin
  caused : origin.cause = .fault why
  supplier : SuppliedFault p g ctx.policy ctx.oracle origin why
  paired : Paired p ctx (callers (a.expose p) origin events) ks
  physical : Explained p ctx a events origin ks

theorem Explained.unwind (proof : Explained p ctx a events origin ks) (family : Family p g) (live : Active p ctx a)
    (eq : origin.cause = .fault why) : Unwind p ctx a events origin ks why :=
  let cut := proof.source family live
  ⟨cut,eq,cut.supplier eq,proof.paired family live eq,proof⟩

theorem Unwind.execution (u : Unwind p ctx a events origin ks why) :
    Provider.Execution g ctx.policy ctx.oracle a.frame [] a.mem a.host (.fault why) (ParallelReturn.unwind ks origin.mem) origin.host := by
  have run := u.physical.ended
  rw [Origin.final,u.caused] at run
  exact Interrupted.fault_iff.mp run

theorem Observed.unwind (cut : Observed p ctx (a.expose p) events origin) (family : Family p g) (live : Active p ctx a)
    (eq : origin.cause = .fault why) : ∃ ks, Unwind p ctx a events origin ks why := by
  obtain ⟨ks,proof⟩ := (observed_iff family live).mp cut
  exact ⟨ks,proof.unwind family live eq⟩

theorem unwind_iff (family : Family p g) (live : Active p ctx a) :
    Provider.Execution g ctx.policy ctx.oracle a.frame [] a.mem a.host (.fault why) n k ↔
      ∃ events origin ks, Unwind p ctx a events origin ks why ∧ ParallelReturn.unwind ks origin.mem = n ∧ origin.host = k := by
  constructor
  · intro run
    obtain ⟨events,origin,ks,cut,eq,mem,host⟩ := (account_iff family live).mpr (Interrupted.fault_iff.mpr run)
    refine ⟨events,origin,ks,cut.unwind family live eq,?_,host⟩
    simpa only [Origin.final,eq,Incident.settle] using mem
  · rintro ⟨_,_,_,trace,rfl,rfl⟩
    exact trace.execution

def Covered (p : Program) (g : Checked) :=
  ∀ name q, Machine.findProc g name = .ok q → q.decl.nativeLeaf.isSome = false → (p.definition name).isSome

theorem noFault (family : Family p g) (live : Active p ctx a) (inside : Covered p g) :
    ¬ Provider.Execution g ctx.policy ctx.oracle a.frame [] a.mem a.host (.fault why) n k := by
  intro run
  obtain ⟨_,_,_,trace,_⟩ := (unwind_iff family live).mp run
  obtain ⟨name,q,_,ext,found,local_,_⟩ := trace.supplier
  have retained := inside name q found local_
  simp [ext] at retained

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
