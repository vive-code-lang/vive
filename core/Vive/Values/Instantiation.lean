import Vive.Values.IR
import Vive.ControlFlow

/-! A recursive generic call can permute its arguments, select constants or
    forward them unchanged. Specialization is infinite precisely when a type
    parameter can flow back to itself below a constructor. This check runs
    once on the source call graph, before native code enumerates instances. -/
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

private def CheckedProc.callSites (p : CheckedProc) : Result (List (String × List Ty)) :=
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
  let some targets := methods.lookup inst.name | return inst
  let some target := targets.lookup inst.types |
    throw s!"no implementation for '{inst.name}<{String.intercalate "," (inst.types.map Ty.spelling)}>'"
  return ⟨target, []⟩

def Checked.selectMethod (p : Checked) (inst : ProcInstance) := MethodTable.select p.methods inst

def Checked.selectCallees (p : Checked) (sites : List ProcInstance) : Result (List ProcInstance) :=
  if p.methods.isEmpty then .ok sites else sites.mapM p.selectMethod

def CheckedProc.calleesAt (proc : CheckedProc) (bindings : List (String × Ty)) : Result (List ProcInstance) := do
  return ProcInstance.atSites (← proc.callSites) bindings

/-- Visit each concrete procedure once, following callees in the order supplied. -/
partial def ProcInstance.reachableFromRoots (roots : List ProcInstance)
    (callees : ProcInstance → Result (List ProcInstance)) : Result (List ProcInstance) := do
  let mut pending := roots
  let mut seen := []
  while true do
    let at_ :: rest := pending | break
    pending := rest
    unless seen.contains at_ do
      seen := at_ :: seen
      pending := (← callees at_) ++ pending
  return seen.reverse

def ProcInstance.reachableFrom (root : ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :=
  ProcInstance.reachableFromRoots [root] callees

/-- The vertex is a formal parameter of a particular procedure. Each edge
    says where a variable goes, and whether that call wraps it in a constructor. -/
private abbrev Vertex := String × String
private structure Edge where
  src : Vertex
  dst : Vertex
  grows : Bool

private partial def variables (t : Ty) (wrapped := false) : List (String × Bool) :=
  match t with
  | .var n => [(n, wrapped)]
  | .buf e | .slots e | .compact e | .ref e | .slice e => variables e true
  | .named _ args => args.flatMap (fun a => variables a true)
  | _ => []

private partial def reaches (edges : List Edge) (dst : Vertex) (pending seen : List Vertex) : Bool :=
  match pending with
  | [] => false
  | at_ :: todo =>
    at_ == dst || if seen.contains at_ then reaches edges dst todo seen
    else reaches edges dst ((edges.filterMap fun e => if e.src == at_ then some e.dst else none) ++ todo) (at_ :: seen)

/-- Generic methods can remain abstract in a library. Every ordinary concrete
    caller must have implementations for its reachable concrete instances. -/
def Checked.methodInstances (p : Checked) : Result (List ProcInstance) := do
  if p.methods.isEmpty then return []
  let roots := p.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some (ProcInstance.mk q.decl.name []) else none
  ProcInstance.reachableFromRoots roots fun inst => do
    let some d := p.findProc? inst.name | throw s!"unknown procedure '{inst.name}'"
    let callees ← d.calleesAt (d.decl.params.zip inst.types)
    (p.selectCallees callees).mapError fun msg => s!"{d.decl.location}: {msg}"

def finiteNativeInstantiations (p : Checked) : Result Unit := do
  let mut edges := []
  for caller in p.procs do
    for (name, types) in ← caller.callSites do
      let some callee := p.findProc? name | throw s!"unknown procedure '{name}'"
      for (arg, param) in types.zip callee.decl.params do
        for (var, grows) in variables arg do
          edges := { src := (caller.decl.name,var), dst := (name,param), grows : Edge } :: edges
  for e in edges do
    if e.grows && reaches edges e.src [e.dst] [] then
      throw s!"unbounded type specialization: {e.src.1}.{e.src.2} grows through {e.dst.1}.{e.dst.2}"

end Vive.Values
