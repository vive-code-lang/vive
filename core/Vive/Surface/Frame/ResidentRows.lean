-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views

/-! Lexical layouts for nested resident editors. Each row records a store
    and its captured index. The layout orders fields and operands without
    evaluating expressions, selecting workers or emitting instructions. -/
namespace Vive.Surface.Frame

/-- Paired endpoints are ordered at capture. Counts stay relative and
    a trailing omitted end denotes the parent's length until the next edit. -/
inductive ChildLimit where
  | count | stop | tail
  deriving Inhabited, BEq

def ChildLimit.select (width : Expr) (endpoint later : Bool) : ChildLimit :=
  if !endpoint then .count
  else if !later && !width.inclusiveEnd && width.windowEnd? matches some (.name {text := "..", ..}) then .tail
  else .stop

structure ChildCut where
  first : String
  limit : String
  kind : ChildLimit
  deriving Inhabited

/-- The suffix captured the current length and no later operand can edit it.
    Its ordering check already bounds the cut before any input transfer. -/
def ChildCut.split? (left right : ChildCut) : Option String :=
  if right.kind == .tail && left.first == "0" && left.limit == right.first then some right.first else none

inductive ChildCall where
  | split (cut : String)
  | window (first count : String)
  | ranges (first stop other end_ : String)

/-- Operation, leading children and relative coordinates in physical order. -/
def ChildCall.layout : ChildCall → String × Nat × List String
  | .split cut => ("split.call",2,[cut])
  | .window first count => ("#window",1,[first,count])
  | .ranges a b c d => ("ranges.call",2,[a,b,c,d])

/-- Each store selects one resident. Capture its index on first use,
    before any later effects. -/
structure ResidentRow where
  parent? : Option Nat
  store : String
  ty : String
  coordinate : Option String
  index : String
  elem : String
  paths : List (String × List String) := []
  deriving Inhabited

structure ResidentCheck where
  item : Expr
  mode : String
  windows : List (List String × String × String)

/-- Use the captured coordinates to validate each leaf before transferring
    any inputs. A short loan tests occupancy without copying the resident.
    A native view instead validates the stored value on read. -/
def residentChecks (calls : Callables) (site : Site) (rows : Array ResidentRow)
    (extent? : String → Option (String × String)) : Array ResidentCheck := Id.run do
  let parents := rows.toList.filterMap (·.parent?)
  let mut paths : Array Expr := #[]
  let mut checks := #[]
  for row in rows, i in [:rows.size] do
    let store := match row.parent? with
      | none => Expr.name (site.token row.store)
      | some parent => if row.store.isEmpty then paths[parent]! else
          (row.store.splitOn ".").foldl (fun base name => .field base (site.token name)) paths[parent]!
    let item := Expr.index store site (.name (site.token row.index))
    paths := paths.push item
    let windows := row.paths.reverse.filterMap fun (name,path) => (extent? name).map (path,·)
    unless windows.isEmpty && parents.contains i do
      let mode := if calls.storageType? row.ty matches some (.view ..) then "" else "&"
      checks := checks.push ⟨item,mode,windows⟩
  return checks

structure ResidentFrame where
  element : String
  slots : List Source.Formal
  arguments : List String
  whole : Bool

def ResidentFrame.signature (frame : ResidentFrame) (callee : Callable) : Source.Signature :=
  {entry := frame.slots.map relaySlot,
   ok := callee.editorExit frame.slots, err := callee.editorExit frame.slots false}

def ResidentFrame.identity (frame : ResidentFrame) (action : List String) :=
  "\n".intercalate (action ++ frame.slots.map (fun f => f.type.getD "word"))

structure ResidentCall where
  inner : Array ResidentFrame
  outer : ResidentFrame
  receiver : ResidentRow
  state : List String

/-- A leaf supplies its whole resident. Each enclosing editor projects
    its child stores and sibling fields together so the inner call never
    receives both a parent and part of that parent. -/
def ResidentCall.layout? (rs : Array ResidentRow) (cuts : ResidentWindows)
    (callee : Callable) (actuals : List String) : Option ResidentCall := Id.run do
  let formals := callee.frame.formals
  let mut rows := []
  let mut row := "resident"
  let mut children := Array.replicate rs.size ([] : List (String × String))
  for r in rs, i in [:rs.size] do
    while formals.any (fun f => f.name == row || f.name == row ++ "_index") do row := row ++ "_"
    rows := (i,row,r) :: rows
    if let some parent := r.parent? then
      children := children.modify parent ((row,r.store) :: ·)
    row := row ++ "_"
  let leaves := rows.filter fun (i,_,_) => children[i]!.isEmpty
  let projection := fun (f : Source.Formal) => leaves.findSome? fun (_,n,r) =>
    (r.paths.lookup f.name).map fun path => cuts.address f.name (String.intercalate "." (n :: path))
  let kept := (formals.zip actuals).filter fun (f,_) => (projection f).isNone
  let live := fun name ty => ({name,type := some ty,live := true} : Source.Formal)
  let mut inputs := leaves.map (fun (_,n,r) => (live n r.elem,n)) ++
    (kept.map fun (f,a) => ({f with type := f.type <|> callee.frame.resultType f.name},a)) ++
    cuts.operands.map fun (name,v) => (live name "word",v)
  let mut args := formals.map fun f => (projection f).getD f.name
  let mut inner := #[]
  for (i,n,r) in rows do
    let mut rest := inputs.tail
    if !children[i]!.isEmpty then
      let members := children[i]! ++ r.paths.map fun (k,fs) => (k,String.intercalate "." fs)
      rest := inputs.filter fun (f,_) => (members.lookup f.name).isNone
      args := args.map fun name => match members.lookup name with
        | none => name
        | some "" => cuts.address name n
        | some path => cuts.address name (n ++ "." ++ path)
    let slots := live n r.elem :: rest.map Prod.fst
    let whole := leaves.length == 1 && inner.isEmpty && cuts.bounds.isEmpty
    let frame : ResidentFrame := ⟨r.elem,slots,args,whole⟩
    if i == 0 then return some ⟨inner,frame,r,rest.map Prod.snd⟩
    inner := inner.push frame
    let index := n ++ "_index"
    args := [n,index] ++ rest.map (·.1.name)
    inputs := rest ++ [(live n r.ty,r.store),(live index "word",r.index)]
  return none

end Vive.Surface.Frame
