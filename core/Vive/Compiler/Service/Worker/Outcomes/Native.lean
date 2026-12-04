-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Samples
import Vive.Compiler.Service.Worker.Schedules.Solo
import Vive.Compiler.Service.Worker.Schedules.Options

/-!
# Observations of the parsed native service body

An outcome is permitted when an actual selector produces it at a
finite budget and the parsed service wrapper reports it. A moving
or waiting thread has no terminal observation.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Profile)

structure Native where
  defs : Definitions
  main : C.Service.Wrapper
  profile : Profile

namespace Native
variable (x : Native)

def driver (sel : Route) := orderAt x.profile.granularity sel x.defs

def Permits (cfg : RunOptions) (r : Response) :=
  ∃ sel n, Worker.target (x.driver sel) x.main cfg n = .ok (some r)

def read (n : Nat) : Reader :=
  fun sel cfg => (Worker.target (x.driver sel) x.main cfg n).toOption.join

theorem issued (ok : x.read n sel cfg = some r) : Worker.target (x.driver sel) x.main cfg n = .ok (some r) := by
  cases v : Worker.target (x.driver sel) x.main cfg n <;> simp_all [read,Except.toOption]

def inspect (n : Nat) : Inspect (x.read n) f := fun sel domain done =>
  Worker.choices (x.driver sel) x.main.input n domain fun scope state sub runs =>
    let report := fun s => (Worker.publish x.main (x.driver sel) s).toOption.join
    done scope (report state) sub (fun cfg h => congrArg report (runs cfg h))

def observed (xs : Samples) := found (x.read xs.budget) xs.routes

theorem realizes (mem : r ∈ x.observed xs cfg) : x.Permits cfg r := by
  obtain ⟨sel,_,hit⟩ := Outcomes.actual mem
  exact ⟨sel,xs.budget,x.issued hit⟩

end Native

end Vive.Compiler.Service.Worker.Outcomes
