-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Program
import Vive.Core.Optimize.FiniteFma.Plan
import Vive.Core.Optimize.RecordFields.Transfer

/-! Worker layouts and selected bodies consumed by inspection and emission. -/
namespace Vive.Core.Optimizer.Workers

/-- The host layout determines how arguments are observed and whether a worker
    carries banks. All algorithm and call-routing choices use these facts. -/
structure Frame extends Procedure where
  banked : Bool
  valueInputs : List Nat
  recordFields : RecordFields.Mapping
  direct : List Nat
  finiteRow : Option FiniteFma.Row
  finiteCaller : Option FiniteFma.Caller

/-- A cloned instruction may reuse this direct entry only for the same
    arguments, with no windows to change their extents. -/
def Frame.usesDirect (w : Frame) (pc : Nat) (name : String) (args : List Nat) (windows : List CallWindow) :=
  w.direct.contains pc && windows.isEmpty && match w.proc.code[pc]? with
    | some (.step (.call callee _ actual []) ..) => callee == name && actual == args
    | _ => false

inductive WorkerVariant where
  | ordinary | range | checked | full | finite
  deriving BEq, Repr

def Frame.variants (e : Frame) : List WorkerVariant :=
  if e.ranges.guarded.isEmpty then
    if e.finiteRow.isSome then [.ordinary,.finite] else [.ordinary]
  else if e.checkedInputs.isNone then [.range,.ordinary]
  else if !e.banked && e.stores.isSome then [.range,.checked,.full] else [.range,.checked]

def WorkerVariant.inputs (v : WorkerVariant) (e : Frame) :=
  if v == .checked then e.valueInputs ++ e.checkedInputs.getD [] else e.valueInputs

def WorkerVariant.mode : WorkerVariant → Optimizer.Body
  | .range => .guarded
  | .full => .full
  | _ => .ordinary

def WorkerVariant.name : WorkerVariant → String
  | .ordinary => "ordinary" | .range => "range" | .checked => "checked"
  | .full => "full" | .finite => "finite"

def goalName : Loops.Goal → String
  | .size => "size" | .speed => "speed"

structure SelectedFrame (p : CheckedProc) (stored : StoredWord.Plan p) where
  variant : WorkerVariant
  targets : List (Loops.Goal × Loops.Selection p stored)

def SelectedFrame.uses (f : SelectedFrame p stored) (kind : Loops.Kind) (head : Option Nat := none) :=
  f.targets.any fun (_,s) => match head with
    | some pc => s.kindAt? pc == some kind
    | none => s.chosen.any (·.kind == kind)

structure WorkerPlan extends Frame where
  bodies : List (SelectedFrame proc storedWords)

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

def WorkerPlan.loopSelections (w : WorkerPlan) (goal : Loops.Goal) : List (String × Loops.Selection w.proc w.storedWords) :=
  w.bodies.flatMap fun frame =>
    frame.targets.filterMap fun (target,selection) =>
      if target == goal then some (frame.variant.name ++ "/" ++ goalName target,selection) else none

end Vive.Core.Optimizer.Workers
