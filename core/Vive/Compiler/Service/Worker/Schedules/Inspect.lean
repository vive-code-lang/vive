-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Schedules.Options

/-!
# Certifying a state predicate across every startup and order

The usual finite frontier is checked at effect granularity. The
option splitter covers all possible launch configurations, and
the frontier contains every productive lane and creation result.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Goal Examined examine)
open Runtime.Service (RunOptions)

def Inspected (defs : Definitions) (main : C.Service.Wrapper) (want : Goal) :=
  ∀ cfg, ∃ k, Examined defs cfg main want k .effect .either

private def probes (defs : Definitions) (main : C.Service.Wrapper) (goal : Goal) (fuel : Nat) :
    Launch.Profiles {} (fun cfg => examine defs cfg main goal fuel .effect .either) [] :=
  examineWith .either defs main goal fuel .effect {} (fun scope v _ seen => Launch.Profiles.single scope v seen) []

def inspect (defs : Definitions) (main : C.Service.Wrapper) (goal : Goal) (fuel : Nat) :
    Option (PLift (Inspected defs main goal)) :=
  let runs := probes defs main goal fuel
  if h : runs.values.all (·.2.isSome) then
    some ⟨fun cfg => by
      obtain ⟨r,mem,eq⟩ := runs.complete cfg
      obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h r mem)
      exact ⟨k,C.Service.Body.Scheduling.examined (eq.trans hit)⟩⟩
  else none

end Vive.Compiler.Service.Worker.Schedules
