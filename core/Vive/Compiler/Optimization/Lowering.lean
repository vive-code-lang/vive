-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization
import Vive.Core.Native.BoundsProof
import Vive.Core.Reference.Callable

namespace Vive.Compiler.Optimization
open Core Reference.FrameOccupancy

/-- The optimizer stage used by the ordinary native lowering request.
The callback classification is the one selected by its host-view ABI. -/
def beforeLayout (p : Checked) (name : String) (admittedFields := false) :=
  Optimizer.run p name (ctx := {admittedFields, isCallback := (HostView.ABI.direct none).isCallback})

/-- Every successful lowering under these optimizer settings retains
this graph, including when the caller supplies a host layout. -/
theorem graph_before_layout {boundary : Native.CallBoundary} (selected : beforeLayout p root boundary.admitsByteLoans = .ok result)
    (ran : Native.Lowering.prepare p root names observe (boundary := boundary)
      (hostLayout := layout) (inputs := inputs) (separate := separate) = .ok l) :
    l.graph = result.graph := by
  obtain ⟨pr,run,graph,_⟩ := Native.Bounds.prepared_program ran
  change beforeLayout p root boundary.admitsByteLoans = .ok pr at run
  cases Except.ok.inj (run.symm.trans selected)
  exact graph

/-- The retained workers in a default native lowering, for any caller-selected
loop policy or storage layout, are precisely the workers inspected by
the callable preflight after a raw denial. -/
theorem callable_graph (ran : Native.Lowering.prepare p root names observe (boundary := boundary)
      (hostLayout := layout) (inputs := inputs) (policy := policy) (separate := separate) = .ok l) :
    Capabilities.callableGraph p root boundary.admitsByteLoans = .ok l.graph := by
  obtain ⟨result,run,graph,_⟩ := Native.Bounds.prepared_program ran
  obtain ⟨⟨called,choices⟩,stage,done⟩ := Result.bind_ok run
  cases done
  change Optimizer.throughCalls p root true {} {admittedFields := boundary.admitsByteLoans, isCallback := (HostView.ABI.direct none).isCallback} = .ok ⟨called,choices⟩ at stage
  simp [Capabilities.callableGraph,stage,graph,bind,Except.bind,pure,Except.pure]

theorem callable_admission (ran : Native.Lowering.prepare p root names observe (boundary := boundary)
      (hostLayout := layout) (inputs := inputs) (policy := policy) (separate := separate) = .ok l)
    (raw : Capabilities.checkCallable p = .error reason) :
    Capabilities.checkCallableRoot p root boundary.admitsByteLoans = Capabilities.checkCallable l.graph :=
  Capabilities.checkCallableRoot_fallback raw (callable_graph ran)

private def choice (w : Optimizer.Procedure) : Option Worker :=
  w.callContext.map fun c => ⟨c.source,w.proc.decl.name,c.arguments⟩

def selectedChoices (program : Optimizer.Program) := program.procedures.filterMap choice

/-- Recover the selected source and input tuple from each prepared worker.
The graph checker discharges the tuple at all reached callers. -/
def choices (l : Native.Lowering) : List Worker :=
  l.workerFrames.filterMap fun w => choice w.toProcedure

def validateLowering (p : Checked) (l : Native.Lowering) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied (Inspect.declarations p) p root)
    (mode : Assumptions := .frame) :
    Except Failure (Certificate p l.graph root mode) :=
  validate p l.graph root frames (choices l) mode

/-- Find the weakest reply contract under which this graph validates. -/
def inspectGraph (p q : Checked) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied (Inspect.declarations p) p root)
    (picks : List Worker := []) :
    Except Failure ((mode : Assumptions) × Certificate p q root mode) := do
  if let .ok aligned := align p q root then return ⟨.frame,.exact aligned⟩
  let modes := if providerFree p then [Assumptions.frame,.unrestricted] else [.unrestricted,.frame]
  for mode in modes do
    if let .ok cert := projectWith p q root frames picks mode then return ⟨mode,cert⟩
  return ⟨.byValue,← projectWith p q root frames picks .byValue⟩

def inspectLowering (p : Checked) (l : Native.Lowering) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied (Inspect.declarations p) p root) :
    Except Failure ((mode : Assumptions) × Certificate p l.graph root mode) :=
  inspectGraph p l.graph root frames (choices l)

end Vive.Compiler.Optimization
