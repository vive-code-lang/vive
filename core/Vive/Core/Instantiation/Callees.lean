import Vive.Core.Instantiation.Selection
import Vive.Core.IR.Program
import Vive.Core.Requirements.Predicate

/-! Reachable instructions, direct calls, and their concrete type arguments. -/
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

@[inline] def CheckedProc.filterMapReachable (p : CheckedProc) (select : Instr → Nat → Option α) :
    Result (List α) := do
  return ProcFlow.selectLive p.code (← p.bodyFlow).live select

def CheckedProc.reachable (p : CheckedProc) : Result (List (Instr × Nat)) :=
  p.filterMapReachable fun ins pc => some (ins, pc)

def CheckedProc.allReachable (p : CheckedProc) : Result Bool := p.bodyFlow.map (·.allReachable)

def CheckedProc.callSites (p : CheckedProc) : Result (List (String × List Ty)) := p.bodyFlow.map (·.calls)

/-- A nominal implementation can add bounds on the arguments forwarded by its receiver. -/
def Checked.checkMethodBounds (p : Checked) (inst target : ProcInstance) : Result Unit := do
  if target.name != inst.name && !target.types.isEmpty then
    let q ← p.procedure target.name
    Requirements.checkArguments p.records q.decl (q.decl.params.zip target.types)

def Checked.selectMethod (p : Checked) (inst : ProcInstance) : Result ProcInstance := do
  let target ← p.methods.select inst
  p.checkMethodBounds inst target
  return target

def Checked.selectCallees (p : Checked) (sites : List ProcInstance) : Result (List ProcInstance) :=
  if p.methods.isEmpty then .ok sites else sites.mapM p.selectMethod

def CheckedProc.calleesAt (proc : CheckedProc) (types : List Ty) : Result (List ProcInstance) := do
  return ProcInstance.atSites (← proc.callSites) (proc.decl.params.zip types)

/-- Use a single procedure index throughout a concrete traversal. -/
def Checked.indexedCallees (p : Checked) (index : Std.HashMap String CheckedProc) (inst : ProcInstance) :
    Result (List ProcInstance) := do
  let some q := index[inst.name]? | throw s!"unknown procedure '{inst.name}'"
  p.selectCallees (← q.calleesAt inst.types)

end Vive.Core
