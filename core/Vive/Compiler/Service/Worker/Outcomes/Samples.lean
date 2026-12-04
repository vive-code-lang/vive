-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Trace
import Vive.C.Service.Body.Scheduling.Creation
import Vive.C.Service.Report

/-!
# Sampling completed responses across launch configurations

A list of selector functions suggests witnesses for a set of
responses. The checker separately verifies that it covers all
schedules. The candidates can include arbitrary finite prefixes.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)

abbrev Route := Nat → Nat

structure Samples where
  routes : List Route
  budget : Nat

def Samples.pair (n : Nat) : Samples := ⟨[id,fun _ => 0,fun _ => 1],n⟩

/-- Try each candidate order with both creation outcomes. The consumer
    verifies the resulting set against every possible schedule. -/
def Samples.starts (xs : Samples) : Samples :=
  let route := fun sel b i => C.Service.Body.Scheduling.packed (sel i,b)
  {xs with routes := xs.routes.flatMap fun sel => [route sel true,route sel false]}

abbrev Reader := Route → RunOptions → Option Response

def found (read : Reader) (routes : List Route) (cfg : RunOptions) :=
  routes.filterMap fun sel => read sel cfg

theorem actual {read : Reader} (hit : r ∈ found read routes cfg) : ∃ sel ∈ routes, read sel cfg = some r :=
  List.mem_filterMap.mp hit

abbrev Inspect (read : Reader) (f : RunOptions → α) :=
  ∀ sel scope, Continue scope (read sel) f → Build scope f

def sample (read : Reader) (one : Inspect read f) (routes : List Route) (s : Domain)
    (done : Continue s (found read routes) f) : Build s f :=
  match routes with
  | [] => done s [] (fun _ h => h) (fun _ _ => rfl)
  | sel::rest => one sel s fun t answer sub hit =>
      sample read one rest t fun final_ results refined tail =>
        done final_ (answer.toList ++ results) (fun c h => sub c (refined c h)) (fun cfg ok => by
          have first := hit cfg (refined cfg ok)
          have others := tail cfg ok
          simp only [found] at *
          cases answer <;> simp [first,others])

end Vive.Compiler.Service.Worker.Outcomes
