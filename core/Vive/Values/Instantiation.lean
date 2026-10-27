import Vive.Values.IR

/-! A recursive generic call can permute its arguments, select constants or
    forward them unchanged. Specialization is infinite precisely when a type
    parameter can flow back to itself below a constructor. This check runs
    once on the source call graph, before native code enumerates instances. -/
namespace Vive.Values

private partial def visitPC (code : Array Instr) (seen : List Nat) (pc : Nat) :
    Result (List Nat) := do
  if seen.contains pc then return seen
  let some ins := code[pc]? | throw s!"invalid value branch target {pc}"
  let seen := pc :: seen
  match ins with
  | .ret _ | .fault => return seen
  | .jump target => visitPC code seen target
  | .step op yes no =>
    let seen ← visitPC code seen yes
    if op.canTakeFailure then visitPC code seen no else pure seen

def CheckedProc.reachable (p : CheckedProc) : Result (List (Instr × Nat)) := do
  -- A trusted nounwind leaf has no Core body or modeled fault edges.
  if p.decl.foreignSymbol.isSome then return []
  let live ← visitPC p.code [] 0
  return p.code.toList.zipIdx.filter fun (_,i) => live.contains i

/-- An invocation after substituting its caller's concrete type arguments. -/
structure ProcInstance where
  name : String
  types : List Ty
  deriving BEq, Inhabited

def ProcInstance.ofCall (name : String) (args : List Ty) (bindings : List (String × Ty)) : ProcInstance :=
  ⟨name, args.map (·.subst bindings)⟩

def CheckedProc.calleesAt (proc : CheckedProc) (bindings : List (String × Ty)) : Result (List ProcInstance) := do
  return (← proc.reachable).filterMap fun (ins, _) => match ins with
    | .step (.call name args _ _) _ _ => some (.ofCall name args bindings)
    | _ => none

/-- Visit each concrete procedure once, following callees in the order supplied. -/
partial def ProcInstance.reachableFrom (root : ProcInstance)
    (callees : ProcInstance → Result (List ProcInstance)) : Result (List ProcInstance) := do
  let mut pending := [root]
  let mut seen := []
  while true do
    let at_ :: rest := pending | break
    pending := rest
    unless seen.contains at_ do
      seen := at_ :: seen
      pending := (← callees at_) ++ pending
  return seen.reverse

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

def finiteNativeInstantiations (p : Checked) : Result Unit := do
  let mut edges := []
  for caller in p.procs do
    for (ins,_) in ← caller.reachable do
      if let .step (.call name types _ _) _ _ := ins then
        let some callee := p.procs.find? (·.decl.name == name) | throw s!"unknown procedure '{name}'"
        for (arg, param) in types.zip callee.decl.params do
          for (var, grows) in variables arg do
            edges := { src := (caller.decl.name,var), dst := (name,param), grows : Edge } :: edges
  for e in edges do
    if e.grows && reaches edges e.src [e.dst] [] then
      throw s!"unbounded type specialization: {e.src.1}.{e.src.2} grows through {e.dst.1}.{e.dst.2}"

end Vive.Values
