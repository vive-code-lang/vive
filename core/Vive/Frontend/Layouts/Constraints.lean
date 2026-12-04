-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Catalog
import Vive.Source.Call

/-! Extract type hints, element links and equalities from physical
    instructions. Call arguments relate formal slots across sites. -/
namespace Vive.Frontend.Layouts
open Source (Declaration Procedure Module Line Call)

structure Caller where
  index : Catalog
  site : Site
  formals : List String

def caller (c : Catalog) (path : String) (p : Procedure) : Caller :=
  ⟨c,siteOf path p.name,p.frame.formals.map (·.name)⟩

def arguments (line : Line) :=
  (Source.statement line.words).2.takeWhile fun w => w != "else" && w != "->" && w != "?"

def Catalog.hostTypes (c : Catalog) : List String → List (String × String)
  | ["field",dst,src,path] =>
    (c.hostFields[path]?.map (dst, ·)).toList ++ ((path.splitOn ".").head?.map (src, ·)).toList
  | ["str-eq",a,b] => [(a,"str"),(b,"str")]
  | ["bool-eq",a,b] => [(a,"bool"),(b,"bool")]
  | ["bool-xor",d,a,b] => [(d,"bool"),(a,"bool"),(b,"bool")]
  | ["bool-set",d,_] => [(d,"bool")]
  | ["bool-word",_,s] => [(s,"bool")]
  | _ => []

def owners (args : List String) : List String :=
  match args with
  | op :: slot :: _ => match op with
    | "alloc" | "grow" | "release" | "store" | "views" | "owner.new" | "owner.grow"
    | "owner.from" | "owner.store" => [slot]
    | "load" | "owner.load" | "owner.len" => (args[2]?).toList
    | "copy" => slot :: (args[3]?).toList
    | _ => []
  | _ => []

def Caller.hints (c : Caller) (args : List String) : List Job :=
  let hints := c.index.hostTypes args ++ (owners args).map (·,"owner")
  hints.filterMap fun (name,ty) => if c.formals.contains name then some ((c.site,name),ty) else none

/-- Direct call modes share the same physical binding and callee
    type requirements. The body reader handles each mode's effects. -/
def directCall (op : String) :=
  ["call","tail","call.isolated"].contains op || op.startsWith "call.permit["

def Caller.calls (c : Caller) : List String → List (String × Call)
  | "fork" :: left :: right :: "with" :: xs =>
    let first := Call.parse ("with" :: xs)
    [(left,first),(right,⟨some (c.formals.filter (!(first.operands.getD []).contains ·)),[]⟩)]
  | op :: name :: xs =>
    if directCall op then
      match Call.parseInputs xs with
      | .ok call => [(name,call)]
      | .error _ => []
    else []
  | _ => []

abbrev Pair := SlotId × SlotId

def Caller.endpoints (c : Caller) (requested : String × Call) : List Pair :=
  match c.index.target? c.site.1 requested.1 with
  | none => []
  | some callee =>
    let inputs := c.index.declarations[callee]!.frame.formals
    let xs := requested.2.operands.getD (c.formals.take inputs.length)
    (xs.zip inputs).filterMap fun (x,f) =>
      if c.formals.contains x then some ((c.site,x),(callee,f.name)) else none

def Caller.pairs (c : Caller) (args : List String) : List Pair :=
  let equal := ((c.calls args).flatMap c.endpoints).reverse
  match args with
  | ["move",x,y] => if c.formals.contains x && c.formals.contains y then ((c.site,x),(c.site,y)) :: equal else equal
  | _ => equal

def Caller.element? (c : Caller) : List String → Option Pair
  | ["get",dst,src,_] => some ((c.site,src),(c.site,dst))
  | _ => none

structure Constraints where
  initial : Facts
  graph : Graph

def link (edges : Links) (x y : SlotId) :=
  edges.alter x fun ds => some (y :: ds.getD [])

def connect (edges : Links) (pair : Pair) :=
  link (link edges pair.1 pair.2) pair.2 pair.1

def hint (facts : Facts) (j : Job) :=
  if facts.contains j.1 then facts else facts.insert j.1 j.2

def Caller.read (c : Caller) (out : Constraints) (line : Line) : Constraints :=
  let args := arguments line
  let initial := (c.hints args).foldl hint out.initial
  let elements := match c.element? args with
    | some (x,y) => link out.graph.elements x y
    | none => out.graph.elements
  let adjacent := (c.pairs args).foldl connect out.graph.adjacent
  ⟨initial,{out.graph with elements,adjacent}⟩

def Catalog.body (index : Catalog) (path : String) (s : Constraints) (d : Declaration) : Constraints :=
  match d.procedure with
  | none => s
  | some p => d.body.foldl (caller index path p).read s

def constraints (modules : List Module) : Constraints :=
  let c := catalog modules
  foldDeclarations modules c.body ⟨c.signatures,{elements := {},adjacent := {},hostNames := c.hostNames}⟩

def collectFacts (modules : List Module) : Facts :=
  let c := constraints modules
  c.graph.close c.initial

end Vive.Frontend.Layouts
