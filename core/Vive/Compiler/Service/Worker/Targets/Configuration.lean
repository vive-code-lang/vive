-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration
import Vive.Compiler.Service.Worker.Targets.Creation

/-!
# Running a preprocessed service from raw process arguments

The public reference command determines the flag list. Its
successful text result entails successful option parsing. The
supplied C parser selects exactly this configuration before the
emitted main invokes its worker.
-/
namespace Vive.Compiler.Service.Worker.Targets

open C.Service (Profile Response Report)
open C.Service.Runtime
open C.Service.Body.Scheduling (Granularity)
variable {c : Product p trusted opts} {target : Profile}

def Evidence.command (ev : Evidence c target) (kind : Granularity) (ticks : Nat → Nat)
    (src : Configuration.Source) (before : Configuration.State) (argv : List String) (env : Bool) (k : Nat) :=
  let orders := ev.toPair.use kind
  let drive := orderAt (schedule kind).granularity ticks (backendFor c.unit target).defs
  Configuration.command src target.observe before argv orders.image.body env (fun cfg => implementation drive cfg k)

theorem Evidence.configured (ev : Evidence c target) (kind : Granularity)
    (input : Configuration.Certificate src target.observe) (chosen : (ev.toPair.use kind).Offered ticks)
    (route : flags? p args = some flags) (use_ : observe || Vive.Compiler.Service.selected p)
    (env : (ev.toPair.use kind).image.body.environment = false ∨ environment = true)
    (from_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧
      (ev.toPair.use kind).image.text ∈ c.unit.definitions ∧
      C.Service.Parser.wrapperAt (ev.toPair.use kind).image.text target = .ok (ev.toPair.use kind).image.body ∧
      ∃ report k, Report.decode text = .ok report ∧ ∀ n ≥ k,
        ev.command kind ticks src before (argv0::flags) environment n = .ok (Response.ordinary target.observe report) := by
  have success := from_
  rw [c.reference route] at success
  obtain ⟨cfg,parsed,_⟩ := Core.Result.bind_ok success
  obtain ⟨generated,mem,image,report,k,decoded,all⟩ := ev.invocation kind chosen route parsed use_ env from_
  refine ⟨generated,mem,image,report,k,decoded,fun n enough => ?_⟩
  rw [Evidence.command,input.ran parsed]
  exact all n enough

end Vive.Compiler.Service.Worker.Targets
