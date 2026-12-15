-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.Membership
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
  declared : String → Bool

def caller (c : Catalog) (path : String) (p : Procedure) (rows : Nat) : Caller :=
  let names := p.frame.formals.map (·.name)
  Analysis.withMembers rows names fun known => ⟨c,siteOf path p.name,names,known⟩

def arguments (line : Line) := match line.content with
  | .supplied c => c.mode.word :: c.target :: c.inputs
  | _ => text (Source.statement line.words).2
where
  text : List String → List String
    | op :: first :: ws =>
      op :: first :: ws.takeWhile (if op == "fork" then (· != "->") else Source.Call.argument)
    | ws => ws

def Catalog.hostTypes (c : Catalog) : List String → List (String × String)
  | ["field",dst,src,path] =>
    (c.hostFields[path]?.map (dst, ·)).toList ++ [(src,Text.before path '.')]
  | ["str-eq",a,b] => [(a,"str"),(b,"str")]
  | ["bool-eq",a,b] => [(a,"bool"),(b,"bool")]
  | ["bool-xor",d,a,b] => [(d,"bool"),(a,"bool"),(b,"bool")]
  | ["bool-set",d,_] => [(d,"bool")]
  | ["bool-word",_,s] => [(s,"bool")]
  | _ => []

def owners (args : List String) : List String :=
  match args with
  | op :: slot :: _ => match op with
    | "release" | "views" | "owner.new" | "owner.grow" | "owner.from" | "owner.store" => [slot]
    | "owner.load" | "owner.len" => (args[2]?).toList
    | "copy" => slot :: (args[3]?).toList
    | _ => []
  | _ => []

def Caller.hints (c : Caller) (args : List String) : List Job :=
  let hints := c.index.hostTypes args ++ (owners args).map (·,"owner")
  hints.filterMap fun (name,ty) => if c.declared name then some ((c.site,name),ty) else none

def Caller.calls (c : Caller) : List String → List (String × Call)
  | "fork" :: left :: right :: xs =>
    let first := Call.parse (Call.given xs)
    Analysis.withMembers c.formals.length (first.operands.getD []) fun sent =>
      [(left,first),(right,⟨some (c.formals.filter (!sent ·)),[]⟩)]
  | op :: name :: xs =>
    if Call.direct op then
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
    let xs := requested.2.operands.getD c.formals
    Analysis.withMembers inputs.length c.formals fun declared =>
      (xs.zip inputs).filterMap fun (x,f) =>
        if declared x then some ((c.site,x),(callee,f.name)) else none

def Caller.pairs (c : Caller) (args : List String) : List Pair :=
  let equal := ((c.calls args).flatMap c.endpoints).reverse
  match args with
  | ["move",x,y] => if c.declared x && c.declared y then ((c.site,x),(c.site,y)) :: equal else equal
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

def Caller.read (c : Caller) (out : Constraints) (line : Line) : Constraints :=
  let args := arguments line
  let initial := Analysis.Associations.extend out.initial (c.hints args)
  let elements := match c.element? args with
    | some (x,y) => link out.graph.elements x y
    | none => out.graph.elements
  let adjacent := (c.pairs args).foldl connect out.graph.adjacent
  ⟨initial,{out.graph with elements,adjacent}⟩

def Catalog.body (index : Catalog) (path : String) (s : Constraints) (d : Declaration) : Constraints :=
  match d.procedure with
  | none => s
  | some p => d.body.foldl (caller index path p d.body.size).read s

def constraints (modules : List Module) : Constraints :=
  let c := catalog modules
  foldDeclarations modules c.body ⟨c.signatures,{elements := {},adjacent := {},hostNames := c.hostNames}⟩

def collectFacts (modules : List Module) : Facts :=
  let c := constraints modules
  c.graph.close c.initial

end Vive.Frontend.Layouts
