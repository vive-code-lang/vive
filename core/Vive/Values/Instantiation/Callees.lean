import Vive.Values.IR.Program
import Vive.ControlFlow

/-! Reachable instructions, direct calls, and their concrete type arguments. -/
namespace Vive.Values

private def CheckedProc.reachableMask (p : CheckedProc) : Result (Array Bool) :=
  (ControlFlow.reachable p.code.size fun pc => match p.code[pc]! with
    | .ret _ | .fault => []
    | .jump target => [target]
    | .step op yes no => if op.canTakeFailure then [yes,no] else [yes]).mapError
      fun pc => s!"invalid value branch target {pc}"

@[inline] private def CheckedProc.filterMapMask (p : CheckedProc) (live : Array Bool)
    (select : Instr → Nat → Option α) : List α := Id.run do
  let mut rows := []
  for h : pc in [:p.code.size] do
    if live[pc]! then
      if let some row := select p.code[pc] pc then rows := row :: rows
  return rows.reverse

/-- Project selected reachable instructions in source order. -/
@[inline] def CheckedProc.filterMapReachable (p : CheckedProc) (select : Instr → Nat → Option α) :
    Result (List α) := do
  -- A trusted nounwind leaf has no Core body or modeled fault edges.
  if p.decl.foreignSymbol.isSome || p.decl.isMethod then return []
  return p.filterMapMask (← p.reachableMask) select

def CheckedProc.reachable (p : CheckedProc) : Result (List (Instr × Nat)) :=
  p.filterMapReachable fun ins pc => some (ins, pc)

/-- Whether every instruction survives specialization. Foreign leaves have no executable body. -/
def CheckedProc.allReachable (p : CheckedProc) : Result Bool := do
  if p.decl.foreignSymbol.isSome || p.decl.isMethod then return p.code.isEmpty
  return (← p.reachableMask).all id

private def callSite? (ins : Instr) (_ : Nat) : Option (String × List Ty) :=
  match ins with
  | .step (.call name args _ _) .. => some (name, args)
  | _ => none

/-- The direct calls in reachable instruction order. -/
def CheckedProc.callSites (p : CheckedProc) : Result (List (String × List Ty)) :=
  p.filterMapReachable callSite?

structure ReachableCalls where
  sites : List (String × List Ty)
  allReachable : Bool

/-- Source instances differ in their type substitutions, but share the same executable PCs. -/
def CheckedProc.reachableCalls (p : CheckedProc) : Result ReachableCalls := do
  if p.decl.foreignSymbol.isSome || p.decl.isMethod then return ⟨[], p.code.isEmpty⟩
  let live ← p.reachableMask
  return ⟨p.filterMapMask live callSite?, live.all id⟩

/-- An invocation after substituting its caller's concrete type arguments. -/
structure ProcInstance where
  name : String
  types : List Ty
  deriving BEq, Inhabited

def ProcInstance.ofCall (name : String) (args : List Ty) (bindings : List (String × Ty)) : ProcInstance :=
  ⟨name, args.map (·.subst bindings)⟩

def ProcInstance.atSites (sites : List (String × List Ty)) (bindings : List (String × Ty)) : List ProcInstance :=
  sites.map fun (name, args) => .ofCall name args bindings

/-- For a plain procedure the existing instance is already the concrete target. -/
def MethodTable.select (methods : MethodTable) (inst : ProcInstance) : Result ProcInstance := do
  let some bindings := methods.lookup inst.name | return inst
  if let some target := bindings.targets.lookup inst.types then return ⟨target, []⟩
  if bindings.hasDefault then return inst
  throw s!"no implementation for '{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>'"

def Checked.selectMethod (p : Checked) (inst : ProcInstance) := MethodTable.select p.methods inst

def Checked.selectCallees (p : Checked) (sites : List ProcInstance) : Result (List ProcInstance) :=
  if p.methods.isEmpty then .ok sites else sites.mapM p.selectMethod

def CheckedProc.calleesAt (proc : CheckedProc) (bindings : List (String × Ty)) : Result (List ProcInstance) := do
  return ProcInstance.atSites (← proc.callSites) bindings

end Vive.Values
