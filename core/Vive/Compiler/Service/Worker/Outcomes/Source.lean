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
open C.Service.Body.Scheduling (Starts)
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

def run (cfg : RunOptions) (ticks : List Nat) (admitted := true) :=
  Schedule.run p.declineAssembly cfg (policy cfg admitted) x.start.1 x.start.2 ticks

def response (cfg : RunOptions) (ticks : List Nat) (admitted := true) := x.finish (x.run cfg ticks admitted)

def Permits (cfg : RunOptions) (r : Response) (admitted := true) :=
  ∃ ticks s h b w, x.run cfg ticks admitted = .ok (.returned s h b,w) ∧ x.answer (Scheduler.report s h b w) = .ok r

theorem issued (hit : x.response cfg ts admitted = some r) : x.Permits cfg r admitted := by
  unfold response finish at hit
  split at hit <;> try contradiction
  rename_i s h b w eq
  refine ⟨ts,s,h,b,w,eq,?_⟩
  cases out : x.answer (Scheduler.report s h b w) <;> simp_all [Except.toOption]

theorem permits_iff : x.Permits cfg r admitted ↔ ∃ ts, x.response cfg ts admitted = some r := by
  constructor
  · rintro ⟨ts,s,h,b,w,steps,answer⟩
    exact ⟨ts,by simp [response,finish,steps,answer,Except.toOption]⟩
  · rintro ⟨ts,hit⟩
    exact x.issued hit

def read (n : Nat) (how : Starts := true) : Reader := fun sel cfg =>
  x.response cfg ((List.range' 0 n).map (how.lanes sel)) (how.select (sel 0)).2

def inspect (n : Nat) (how : Starts := true) : Inspect (x.read n how) f := fun sel domain done =>
  traceWith (how.select (sel 0)).2 (how.lanes sel) p.declineAssembly 0 n x.start.1 x.start.2 domain fun scope raw sub runs =>
    done scope (x.finish raw) sub (fun cfg h => congrArg x.finish (runs cfg h))

def observed (xs : Samples) (cfg : RunOptions) (how : Starts := true) := found (x.read xs.budget how) xs.routes cfg

def Possible (cfg : RunOptions) (r : Response) (how : Starts) :=
  match how with
  | .fixed b => x.Permits cfg r b
  | .either => ∃ b, x.Permits cfg r b

theorem realizes (mem : r ∈ x.observed xs cfg how) : x.Possible cfg r how := by
  obtain ⟨route,_,hit⟩ := Outcomes.actual mem
  have h : x.Permits cfg r (how.select (route 0)).2 := x.issued hit
  cases how with
  | fixed b => exact h
  | either => exact ⟨_,h⟩

end Source

end Vive.Compiler.Service.Worker.Outcomes
