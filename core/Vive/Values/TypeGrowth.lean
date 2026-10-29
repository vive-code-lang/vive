import Vive.Values.IR.Declarations

/-! Check whether a type variable can return to itself beneath another
    constructor. Procedure calls and record fields share this criterion. -/
namespace Vive.Values.TypeGrowth

abbrev Vertex := String × String
structure Edge where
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

/-- An argument contributes a growing edge only when it wraps a caller variable. -/
def add (edges : List Edge) (caller callee : String) (params : List String) (args : List Ty) : List Edge := Id.run do
  let mut result := edges
  for (arg,param) in args.zip params do
    for (var,grows) in variables arg do
      result := ⟨(caller,var),(callee,param),grows⟩ :: result
  return result

def check (edges : List Edge) : Result Unit := do
  for e in edges do
    if e.grows && reaches edges e.src [e.dst] [] then
      throw s!"unbounded type specialization: {e.src.1}.{e.src.2} grows through {e.dst.1}.{e.dst.2}"

end Vive.Values.TypeGrowth
