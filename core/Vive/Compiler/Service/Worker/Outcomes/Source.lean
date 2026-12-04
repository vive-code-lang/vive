-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Samples
import Vive.Compiler.Service.Worker.Status

/-!
# Responses permitted by the service reference scheduler

The source set uses the actual entry, memory, grants and scheduler
report for each finite sequence of ticks. Only terminal runs issue
an observation. Faults publish the service fault status.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)

open Reference Interleaving
open Runtime.Service (Grants)

structure Source (p : Checked) where
  root : CheckedProc
  grants : Grants
  entry : Service.entry p.declineAssembly = .ok (root,grants)
  observe : Bool

namespace Source
variable (x : Source p)

def start := Wrapper.initial p.declineAssembly x.root x.grants

def answer (out : Scheduler.Outcome) :=
  Wrapper.expected x.observe (Launch.encode x.root out)

def finish : Result Stock → Option Response
  | .ok (.returned stop held banks,w) => (x.answer (Scheduler.report stop held banks w)).toOption
  | _ => none

def run (cfg : RunOptions) (ticks : List Nat) :=
  Schedule.run p.declineAssembly cfg (policy cfg) x.start.1 x.start.2 ticks

def response (cfg : RunOptions) (ticks : List Nat) := x.finish (x.run cfg ticks)

def Permits (cfg : RunOptions) (r : Response) :=
  ∃ ticks s h b w, x.run cfg ticks = .ok (.returned s h b,w) ∧ x.answer (Scheduler.report s h b w) = .ok r

theorem issued (hit : x.response cfg ts = some r) : x.Permits cfg r := by
  unfold response finish at hit
  split at hit <;> try contradiction
  rename_i s h b w eq
  refine ⟨ts,s,h,b,w,eq,?_⟩
  cases out : x.answer (Scheduler.report s h b w) <;> simp_all [Except.toOption]

theorem permits_iff : x.Permits cfg r ↔ ∃ ts, x.response cfg ts = some r := by
  constructor
  · rintro ⟨ts,s,h,b,w,steps,answer⟩
    exact ⟨ts,by simp [response,finish,steps,answer,Except.toOption]⟩
  · rintro ⟨ts,hit⟩
    exact x.issued hit

def read (n : Nat) : Reader := fun sel cfg => x.response cfg ((List.range' 0 n).map sel)

def inspect (n : Nat) : Inspect (x.read n) f := fun sel domain done =>
  traceAt sel p.declineAssembly 0 n x.start.1 x.start.2 domain fun scope raw sub runs =>
    done scope (x.finish raw) sub (fun cfg h => congrArg x.finish (runs cfg h))

def observed (xs : Samples) := found (x.read xs.budget) xs.routes

theorem realizes (mem : r ∈ x.observed xs cfg) : x.Permits cfg r := by
  obtain ⟨route,_,hit⟩ := Outcomes.actual mem
  exact x.issued hit

end Source

end Vive.Compiler.Service.Worker.Outcomes
