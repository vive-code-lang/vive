import Vive.ControlFlow
import Vive.Core.IR.Declarations

/-! Check whether a type variable can return to itself beneath another
    constructor. Procedure calls and record fields share this criterion. -/
namespace Vive.Core.TypeGrowth

abbrev Vertex := String × String
structure Edge where
  src : Vertex
  dst : Vertex
  grows : Bool

def variables (t : Ty) (wrapped := false) : List (String × Bool) :=
  match t with
  | .var n => [(n, wrapped)]
  | .view _ e | .array _ e | .arrayPrefix _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => variables e true
  | .named _ args => args.flatMap (fun a => variables a true)
  | _ => []

def isGround (t : Ty) : Bool := (variables t).isEmpty

/-- An argument contributes a growing edge only when it wraps a caller variable. -/
def add (edges : List Edge) (caller callee : String) (params : List String) (args : List Ty) : List Edge := Id.run do
  let mut result := edges
  for (arg,param) in args.zip params do
    for (var,grows) in variables arg do
      result := ⟨(caller,var),(callee,param),grows⟩ :: result
  return result

def check (edges : List Edge) : Result Unit := do
  unless edges.any (·.grows) do return
  let mut ids : Std.HashMap Vertex Nat := {}
  for e in edges do
    for vertex in [e.src,e.dst] do
      unless ids.contains vertex do ids := ids.insert vertex ids.size
  let mut graph := Array.replicate ids.size []
  for e in edges do graph := graph.modify ids[e.src]! (ids[e.dst]! :: ·)
  let mut component := Array.replicate ids.size 0
  for (members,id) in (Vive.ControlFlow.components? graph).get!.zipIdx do
    for v in members do component := component.set! v id
  for e in edges do
    if e.grows && component[ids[e.src]!]! == component[ids[e.dst]!]! then
      throw s!"unbounded type specialization: {e.src.1}.{e.src.2} grows through {e.dst.1}.{e.dst.2}"

end Vive.Core.TypeGrowth
