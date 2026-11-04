import Vive.Core.IR.Program

/-! Reachable instructions, direct calls, and their concrete type arguments. -/
namespace Vive.Core

def CheckedProc.reachableMask (p : CheckedProc) : Result (Array Bool) :=
  p.graph.flow.get.map (·.live)

/-- Foreign and abstract declarations expose no executable call sites. -/
private def CheckedProc.bodyFlow (p : CheckedProc) : Result ProcFlow :=
  if p.decl.nativeLeaf.isSome || p.decl.isMethod then .ok ⟨#[], [], p.code.isEmpty⟩
  else p.graph.flow.get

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

instance : Hashable ProcInstance := ⟨fun inst => hash inst.name⟩

/-- For a plain procedure the existing instance is already the concrete target. -/
def MethodTable.select (methods : MethodTable) (inst : ProcInstance) : Result ProcInstance := do
  let some bindings := methods.lookup inst.name | return inst
  if let some target := bindings.targets.lookup inst.types then return ⟨target, []⟩
  if bindings.hasDefault then return inst
  throw s!"no implementation for '{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>'"

def Checked.selectMethod (p : Checked) (inst : ProcInstance) := MethodTable.select p.methods inst

def Checked.selectCallees (p : Checked) (sites : List ProcInstance) : Result (List ProcInstance) :=
  if p.methods.isEmpty then .ok sites else sites.mapM p.selectMethod

def CheckedProc.calleesAt (proc : CheckedProc) (types : List Ty) : Result (List ProcInstance) := do
  return ProcInstance.atSites (← proc.callSites) (proc.decl.params.zip types)

end Vive.Core
