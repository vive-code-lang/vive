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
def Gate.enter (g : Gate) (vars : Machine.Vars) (base : Bases) (f : Frame) : Option Frame := do
  match g.action with
  | .paint paint => g.fillEnter paint vars base f
  | .copy tmp ref =>
    let j ← g.job vars f.slots base
    if j.accepts base then
      let i := j.stop-1
      let slots := ref.elim f.slots fun r => f.slots.set! r (some (.descriptor ⟨j.src.region,j.src.position i j.width,1⟩))
      let slots ← Machine.set vars slots tmp (Machine.decode vars tmp (j.row f.heap i))
      return ⟨g.finish, ← Machine.put vars slots g.index j.stop.toNat, j.prefix f.heap j.count⟩
    return {f with label := g.header}

def coldStep (c : Code) (base : Bases) (f : Frame) : Status :=
  (Group.step (fun _ => none) base c f []).visible

def step (h : Code) (base : Bases) (f : Frame) : Status :=
  match readGate h with
  | none => coldStep h base f
  | some (l,g) =>
    if f.label = l then ((g.enter h.worker.vars base f).map Status.running).getD .undefined
    else coldStep h base f

def iterate (next : Frame → Status) : Nat → Frame → Status
  | 0,f => .running f
  | n+1,f => match next f with
    | .running w => iterate next n w
    | other => other

abbrev cold (c : Code) (base : Bases) := iterate (coldStep c base)
abbrev execute (h : Code) (base : Bases) := iterate (step h base)

def run (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) : Status :=
  match Machine.parse u name with
  | none => .undefined
  | some h => execute h base fuel (Machine.initial h s heap)

end Vive.C.Objects.Bulk
