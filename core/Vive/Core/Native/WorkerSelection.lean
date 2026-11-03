-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.Target
import Vive.Core.Optimize.Loops.Worker

namespace Vive.Core.Native

inductive WorkerVariant where
  | ordinary | range | checked | full | finite
  deriving BEq, Repr

def Emitter.variants (e : Emitter) : List WorkerVariant :=
  if e.ranges.guarded.isEmpty then
    if e.finiteRow.isSome then [.ordinary,.finite] else [.ordinary]
  else if e.checkedInputs.isNone then [.range,.ordinary]
  else if e.stores.isSome then [.range,.checked,.full] else [.range,.checked]

def WorkerVariant.frame (v : WorkerVariant) (e : Emitter) : Emitter :=
  {e with valueInputs := if v == .checked then e.valueInputs ++ e.checkedInputs.getD [] else e.valueInputs}

def WorkerVariant.mode : WorkerVariant → Optimizer.Body
  | .range => .guarded
  | .full => .full
  | _ => .ordinary

private def WorkerVariant.name : WorkerVariant → String
  | .ordinary => "ordinary" | .range => "range" | .checked => "checked"
  | .full => "full" | .finite => "finite"

/-- A portable export chooses among these profiles at native compile time.
    Architecture-specific recipes compete only on platforms that render them. -/
inductive LoopTarget where
  | size | speed | clangX86 | gccX86
  deriving BEq, Repr

def LoopTarget.goal : LoopTarget → Loops.Goal
  | .size => .size
  | _ => .speed

def LoopTarget.test : LoopTarget → String
  | .size => ""
  | .speed => "defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"
  | .clangX86 => Target.clangX86Speed
  | .gccX86 => Target.gccX86Speed

private def LoopTarget.name : LoopTarget → String
  | .size => "size" | .speed => "speed" | .clangX86 => "clangX86" | .gccX86 => "gccX86"

def LoopTarget.supports (t : LoopTarget) (e : Emitter) (o : Loops.Offer) : Bool :=
  match o.kind with
  | .strip => t == .gccX86
  | .structured => t == .clangX86
  | .repeatStore =>
    match e.loops.patterns.loops.get? o.entry with
    | some (.repeatStore loop) => loop.layout.bytes != 3 || t == .clangX86
    | _ => false
  | _ => true

private def Emitter.targets (e : Emitter) : List LoopTarget :=
  let r := e.loops
  [.size,.speed] ++ (if r.structuredLoops.any (fun l => l.limit matches .lit _) ||
      r.patterns.loops.toList.any (fun ⟨_,l⟩ => match l with
        | .repeatStore loop => loop.layout.bytes == 3
        | _ => false) then [.clangX86] else []) ++
    (if r.strips.isEmpty then [] else [.gccX86])

def Emitter.loopContext (e : Emitter) (folds : List LinearByteFold.Plan) (variant : WorkerVariant) :=
  let words := e.recordWords
  Loops.Worker.context e.toProcedure ⟨fun _ => words⟩ (!e.recordFields.isEmpty) folds
    (if variant == .finite then e.finiteRow else none)

def Emitter.profileSelections (e : Emitter) (c : Loops.Worker.Context e.proc) (v : WorkerVariant) :=
  let extras := c.offers e.loops.info
  e.targets.map fun t =>
    (t, Loops.Worker.select e.toProcedure extras t.goal v.mode e.banked (t.supports e))

structure SelectedFrame (p : CheckedProc) where
  variant : WorkerVariant
  context : Loops.Worker.Context p
  targets : List (LoopTarget × Loops.Selection)

def SelectedFrame.uses (f : SelectedFrame p) (kind : Loops.Kind) (head : Option Nat := none) :=
  f.targets.any fun (_,s) => match head with
    | some pc => s.kindAt? pc == some kind
    | none => s.chosen.any (·.kind == kind)

structure WorkerPlan extends Emitter where
  bodies : List (SelectedFrame proc)

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

/-- Frame-sensitive selection is performed once before prototypes, helper
    declarations, diagnostics and worker bodies consume the same choices. -/
def Emitter.prepareWorker (e : Emitter) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : WorkerPlan := Id.run do
  let folds := Loops.Worker.folds e.graph e.proc e.loops.info read prepared
  let mut bodies := []
  for variant in e.variants do
    let frame := variant.frame e
    let c := frame.loopContext folds variant
    let selected : SelectedFrame e.proc := ⟨variant,c,frame.profileSelections c variant⟩
    if variant != .finite || selected.uses .finiteFma then bodies := selected :: bodies
  let finiteRow := e.finiteRow.filter fun r => bodies.any (·.uses .finiteFma r.head)
  return {toEmitter := {e with finiteRow}, bodies := bodies.reverse}

def Lowering.selectWorkers (l : Lowering) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : List WorkerPlan :=
  let workers := l.emitters.map fun e => e.prepareWorker read prepared
  let finite := workers.filterMap fun w => w.finiteRow.map (·.name)
  workers.map fun w =>
    let caller := w.finiteCaller.bind fun c =>
      let calls := c.calls.filter (fun (_,name) => finite.contains name)
      if calls.isEmpty then none else some {c with calls}
    {w with finiteCaller := caller}

/-- The diagnostic entry point uses the same frame variants, table inputs and
    target selections as ordinary C emission. -/
def Emitter.loopSelections (e : Emitter) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) (goal : Loops.Goal) :
    Result (List (String × Loops.Selection)) := do
  return (e.prepareWorker read prepared).bodies.flatMap fun frame =>
    frame.targets.filterMap fun (target,selection) =>
      if target.goal == goal then some (frame.variant.name ++ "/" ++ target.name,selection) else none

end Vive.Core.Native
