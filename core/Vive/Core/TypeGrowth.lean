import Vive.ControlFlow
import Vive.Core.TypeGrowth.Variables

/-! Check whether a type variable can return to itself beneath another
    constructor. Procedure calls and record fields share this criterion. -/
namespace Vive.Core.TypeGrowth

abbrev Vertex := String × String
structure Edge where
  src : Vertex
  dst : Vertex
  grows : Bool

def link (caller callee : String) (param : String) (v : String × Bool) : Edge :=
  ⟨(caller,v.1),(callee,param),v.2⟩

/-- Pair each argument with its callee parameter. An occurrence grows
    only when a constructor wraps the caller variable. -/
def add (edges : List Edge) (caller callee : String) (params : List String) (args : List Ty) : List Edge :=
  match params, args with
  | param :: ps, arg :: ts =>
    let more := (variables arg).foldl (fun es v => link caller callee param v :: es) edges
    add more caller callee ps ts
  | _, _ => edges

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
