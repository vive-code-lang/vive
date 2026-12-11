import Vive.Analysis.Indexed
import Vive.ControlFlow.Forest
import Vive.Core.TypeGrowth.Variables

/-! Check whether a type variable can return to itself beneath another
    constructor. Procedure calls and record fields share this criterion. -/
namespace Vive.Core.TypeGrowth

abbrev Vertex := String × String
structure Edge where
  src : Vertex
  dst : Vertex
  grows : Bool
  deriving BEq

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

abbrev IDs := Std.HashMap Vertex Nat
abbrev Network := Vive.ControlFlow.Forest.Graph

def intern (ids : IDs) (v : Vertex) := ids.insertIfNew v ids.size
def endpoints (ids : IDs) (e : Edge) := intern (intern ids e.src) e.dst
def index (es : List Edge) := es.foldl endpoints (Std.HashMap.emptyWithCapacity es.length)

def connect (ids : IDs) (graph : Network) (e : Edge) := graph.modify ids[e.src]! (ids[e.dst]! :: ·)
def graph (ids : IDs) (es : List Edge) := es.foldl (connect ids) (Array.replicate ids.size [])

@[inline] def record (xs : Array Nat) (item : List Nat × Nat) := item.1.foldl (fun out v => out.set! v item.2) xs
def labels (n : Nat) (trees : List (List Nat)) :=
  Analysis.Indexed.foldl trees (Array.replicate n 0) fun out i vertices => record out (vertices,i)

def bad (ids : IDs) (out : Array Nat) (e : Edge) := e.grows && out[ids[e.src]!]! == out[ids[e.dst]!]!

/-- Return the first growing edge whose endpoints lie in the same
    strongly connected component. Without growth there is no graph to build. -/
def first? (es : List Edge) : Option Edge :=
  if es.any Edge.grows then
    let ids := index es
    let trees := (Vive.ControlFlow.components? (graph ids es)).get!
    es.find? (bad ids (labels ids.size trees))
  else none

def why (e : Edge) := s!"unbounded type specialization: {e.src.1}.{e.src.2} grows through {e.dst.1}.{e.dst.2}"

@[inline] def check (es : List Edge) (report : Edge → String := why) : Result Unit :=
  match first? es with
  | none => .ok ()
  | some edge => .error (report edge)

end Vive.Core.TypeGrowth
