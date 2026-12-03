-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Ranges
import Vive.Core.Optimize.Initialization.Flow
import Vive.Analysis.Reachable

/-! Follow the unique holder of an omitted word through physical
    instructions. A literal overwrite ends that word's obligation.
    At a publication every cell has to be initialized. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference

abbrev Caller := Initialization.Flow.Caller
abbrev Site := Initialization.Flow.Site
abbrev Action := Initialization.Flow.Action

abbrev resume := Initialization.Flow.resume
abbrev child (g : Checked) : Site → String → List Nat → Nat → Nat → Option Site := Initialization.Flow.child g.findProc?
abbrev operation (g : Checked) : Nat → Site → Op → Nat → Nat → Option Action := Initialization.Flow.operation g.findProc?
abbrev action (g : Checked) : Nat → Site → Option Action := Initialization.Flow.action g.findProc?

abbrev Segment := Site × Interval

def Action.regions (interval : Interval) : Action → Result (List Segment)
  | .pass next => .ok (next.map (·,interval))
  | .read i next => if Includes interval i then .error "load before initialization" else .ok [(next,interval)]
  | .write i next => .ok ((remove interval (i,i+1)).map (next,·))

def edges (g : Checked) (words : Nat) (v : Segment) : Result (List Segment) :=
  match action g words v.1 with
  | none => .error s!"{v.1.name}:{v.1.pc} may expose the owner"
  | some a => a.regions v.2

def start (p : Site) (words : Nat) (ranges : Initialization.ZeroRanges) :=
  (omitted words ranges).map (p,·)

def review (g : Checked) (p : Site) (words : Nat) (ranges : Initialization.ZeroRanges) : Result (List Segment) := do
  unless ranges.all (fun r => r.1 < r.2 && r.2 ≤ words) do throw "default store exceeds allocation"
  Analysis.Reachable.reachableFromRoots (start p words ranges) (edges g words)

end Vive.Compiler.Optimization.OwnerDefaults
