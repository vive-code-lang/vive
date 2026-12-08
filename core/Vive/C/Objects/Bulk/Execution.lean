-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Fill
import Vive.C.Objects.Group.Program
import Vive.C.Objects.Bulk.Job

namespace Vive.C.Objects.Bulk
open Machine (Bases Code Slots Status Frame)

def Gate.job (g : Gate) (vars : Machine.Vars) (cells : Slots) (base : Bases) : Option Job := do
  let env := Machine.env vars cells base
  return ⟨← Machine.descriptor vars cells g.src, ← Machine.descriptor vars cells g.dst,
    ← env.word (.load (.outer g.index)), ← env.word g.limit, g.width⟩

/-- Interpret the helper and its enclosing branch. A declined copy leaves
    storage intact and falls through to the next physical label. -/
def Gate.enter (g : Gate) (vars : Machine.Vars) (fold : Bool) (base : Bases) (f : Frame) : Option Frame := do
  if let some (.literal kind seed) := g.fill then return ← g.fixedEnter kind seed vars base f
  if let some (.slot ty) := g.fill then return ← g.fillEnter ty fold vars base f
  let j ← g.job vars f.slots base
  if j.accepts base then
    return ⟨g.finish, ← Machine.put vars f.slots g.index j.stop.toNat, j.prefix f.heap j.count⟩
  return {f with label := g.header}

def coldStep (c : Code) (base : Bases) (f : Frame) : Status :=
  (Group.step (fun _ => none) base c f []).visible

def step (h : Code) (fold : Bool) (base : Bases) (f : Frame) : Status :=
  match readGate h.worker with
  | none => coldStep h base f
  | some (l,g) =>
    if f.label = l then ((g.enter h.worker.vars fold base f).map Status.running).getD .undefined
    else coldStep h base f

def iterate (next : Frame → Status) : Nat → Frame → Status
  | 0,f => .running f
  | n+1,f => match next f with
    | .running w => iterate next n w
    | other => other

abbrev cold (c : Code) (base : Bases) := iterate (coldStep c base)
abbrev execute (h : Code) (fold : Bool) (base : Bases) := iterate (step h fold base)

def run (u : TranslationUnit) (name : String) (fold : Bool) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) : Status :=
  match Machine.parse u name with
  | none => .undefined
  | some h => execute h fold base fuel (Machine.initial h s heap)

end Vive.C.Objects.Bulk
