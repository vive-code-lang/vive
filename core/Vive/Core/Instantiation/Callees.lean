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

/-- An invocation after substituting its caller's concrete type arguments. -/
structure ProcInstance where
  name : String
  types : List Ty
  deriving BEq, Inhabited

def ProcInstance.spelling (i : ProcInstance) : String :=
  if i.types.isEmpty then i.name else
    i.name ++ "<" ++ String.intercalate "," (i.types.map Ty.spelling) ++ ">"

def ProcInstance.ofCall (name : String) (args : List Ty) (bindings : List (String × Ty)) : ProcInstance :=
  ⟨name, args.map (·.subst bindings)⟩

def ProcInstance.atSites (sites : List (String × List Ty)) (bindings : List (String × Ty)) : List ProcInstance :=
  sites.map fun (name, args) => .ofCall name args bindings

instance : LawfulBEq ProcInstance where
  rfl := by
    rintro ⟨name,types⟩
    change (name == name && types == types) = true
    simp
  eq_of_beq := by
    rintro ⟨name,types⟩ ⟨other,args⟩ equal
    change (name == other && types == args) = true at equal
    have both : name = other ∧ types = args := by simpa using equal
    simp [both.1,both.2]

instance : Hashable ProcInstance := ⟨fun inst => hash (inst.name,inst.types)⟩

/-- For a plain procedure the existing instance is already the concrete target. -/
def MethodTable.select (methods : MethodTable) (inst : ProcInstance) : Result ProcInstance := do
  let some bindings := methods.lookup inst.name | return inst
  if let some target := bindings.targets.lookup inst.types then return ⟨target, []⟩
  if let some target := bindings.receiverTarget? inst.types then return ⟨target, inst.types.tail⟩
  if bindings.hasDefault then return inst
  if let some (target,types) := bindings.familyTarget? inst.types then return ⟨target,types⟩
  throw s!"no implementation for '{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>'"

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
