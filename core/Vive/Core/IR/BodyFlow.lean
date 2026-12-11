-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

/-! Checked control flow, including calls made by foreign drivers. -/
namespace Vive.Core

def CheckedProc.reachableMask (p : CheckedProc) : Result (Array Bool) :=
  p.graph.flow.get.map (·.live)

/-- A foreign driver has no Vive instructions. Its scoped callback still
    contributes a call edge for specialization, fault effects and linkage. -/
@[inline] def Proc.bodyFlow (d : Proc) (code : Array Instr)
    (analyze : Unit → Result ProcFlow := fun _ => ProcFlow.ofCode code) : Result ProcFlow :=
  if d.nativeLeaf.isSome || d.isMethod then .ok ⟨#[], d.callback.toList, code.isEmpty⟩
  else analyze ()

def CheckedProc.bodyFlow (p : CheckedProc) : Result ProcFlow :=
  p.decl.bodyFlow p.code fun _ => p.graph.flow.get

@[inline] def CheckedProc.foldReachable (q : CheckedProc) (init : α) (step : α → Instr → Nat → α) : Result α := do
  return ProcFlow.foldLive q.code (← q.bodyFlow).live init step

@[inline] def CheckedProc.filterMapReachable (p : CheckedProc) (select : Instr → Nat → Option α) :
    Result (List α) := do
  return ProcFlow.selectLive p.code (← p.bodyFlow).live select

@[inline] def ProcFlow.firstLive (code : Array Instr) (live : Array Bool)
    (select : Instr → Nat → Option α) : Option α := Id.run do
  let mut first := none
  for h : pc in [:live.size] do
    if live[pc] then
      if let some row := select code[pc]! pc then
        first := some row
        break
  return first

/-- Visit reachable instructions by increasing PC and stop at the first match. -/
@[inline] def CheckedProc.firstReachable? (p : CheckedProc) (select : Instr → Nat → Option α) :
    Result (Option α) := do
  return ProcFlow.firstLive p.code (← p.bodyFlow).live select

@[inline] def CheckedProc.anyReachable (p : CheckedProc) (test : Instr → Bool) : Result Bool := do
  return (← p.firstReachable? fun ins _ => if test ins then some () else none).isSome

def CheckedProc.reachable (p : CheckedProc) : Result (List (Instr × Nat)) :=
  p.filterMapReachable fun ins pc => some (ins, pc)

def CheckedProc.allReachable (p : CheckedProc) : Result Bool := p.bodyFlow.map (·.allReachable)

def CheckedProc.callSites (p : CheckedProc) : Result (List (String × List Ty)) := p.bodyFlow.map (·.calls)

end Vive.Core
