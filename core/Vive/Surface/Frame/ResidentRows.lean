-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Source.Signature.Labels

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
  | .window first count => ("window.call",1,[first,count])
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
@[specialize] def residentChecks {m} [Monad m] (calls : Callables) (site : Site) (rows : Array ResidentRow)
    (extent? : String → Option (String × String)) (operand : String → m Expr) : m (Array ResidentCheck) := do
  let parents := rows.toList.filterMap (·.parent?)
  let mut paths : Array (Expr × Bool) := #[]
  let mut checks := #[]
  for row in rows, i in [:rows.size] do
    let store ← match row.parent? with
      | none => operand row.store
      | some parent =>
        let base := paths[parent]!.1
        pure <| if row.store.isEmpty then base else
          (row.store.splitOn ".").foldl (fun p name => .field p (site.token name)) base
    let item := Expr.index store site (← operand row.index)
    let native := row.parent?.any (fun i => paths[i]!.2) || (calls.storageType? row.ty matches some (.view ..))
    paths := paths.push (item,native)
    let windows := row.paths.reverse.filterMap fun (name,path) => (extent? name).map (path,·)
    unless windows.isEmpty && parents.contains i do
      checks := checks.push ⟨item,if native then "" else "&",windows⟩
  return checks

structure ResidentFrame where
  element : String
  slots : List Source.Formal
  arguments : List String
  whole : Bool

private def markers (c : Callable) := c.frame.entry.filter fun | .slot _ => false | _ => true

def ResidentFrame.signature (frame : ResidentFrame) (callee : Callable) : Source.Signature :=
  let (ok,err) := callee.editorExits frame.slots
  let sig : Source.Signature := {entry := frame.slots.map relaySlot ++ markers callee,ok,err}
  if sig.protectedSlots.isEmpty then sig else sig.relabel SourceSlots.operandName

/-- The selected index replaces the first slot. Other literals follow
    the worker's order, including forwarded editable inputs. -/
def ResidentFrame.reads (frame : ResidentFrame) (i : Nat) :=
  i == 0 || frame.slots[i]?.any fun f => f.mode matches .read | .value

def ResidentFrame.identity (frame : ResidentFrame) (action : List String) :=
  "\n".intercalate (action ++ frame.slots.map (fun f => f.type.getD "word"))

structure ResidentCall where
  inner : Array ResidentFrame
  outer : ResidentFrame
  receiver : ResidentRow
  state : List String

/-- A cut can name a group while the target declares ordinary slots.
    The relay keeps those slots in order and the caller supplies their
    one original marker. A declaration group keeps its identity. -/
private def relayFields (calls : Callables) (target : String) (c : Callable) (args : List String) :
    Callable × List (Source.Field × Option String) := Id.run do
  -- A lexical target already has its lifted declaration, including captures.
  let cut := if c.lexical && !calls.frames.isEmpty then
      ((c.writtenFrame args).layout.atCut calls 0 args).callee else c
  let row := cut.storageRoles.zipWith (fun f n => (f,some n)) args
  if calls.frames.isEmpty || !cut.frame.hasGroups then return (c,row)
  let .ok (some d) := if c.lexical then .ok (some c) else calls.lookup target | return (c,row)
  let declared := d.storageRoles
  if sameCut calls declared args then return (c,row)
  let some slots := declared.flatMapM (CallLayout.atCut.expand calls d.modulePath)
    | return (c,row)
  let mut rest := slots
  let mut fields := #[]
  for (field,arg) in row do
    if let .group name := field then
      let some (group,_) := calls.frame? name | return (c,row)
      let cols := rest.take group.fields.length
      rest := rest.drop group.fields.length
      if let first::more := cols then
        if cols.all (fun | .slot f => f.brand.isNone | _ => false) then
          fields := fields.push (first,arg)
          for col in more do fields := fields.push (col,none)
          continue
    else rest := rest.tail
    fields := fields.push (field,arg)
  let row := fields.toList
  let bound := {c with frame.entry := row.map Prod.fst}
  return (bound.withDeclaredGrants c calls,row)

/-- A leaf supplies its whole resident. Each enclosing editor projects
    its child stores and sibling fields together so the inner call never
    receives both a parent and part of that parent. -/
def ResidentCall.layout? (rs : Array ResidentRow) (cuts : ResidentWindows)
    (calls : Callables) (target : String) (callee : Callable) (actuals : List String) :
    Option (Callable × ResidentCall) := Id.run do
  let (callee,fields) := relayFields calls target callee actuals
  let mut rows := []
  let mut row := Identifier.privatePrefix ++ "row"
  let mut children := Array.replicate rs.size ([] : List (String × String))
  for r in rs, i in [:rs.size] do
    rows := (i,row,r) :: rows
    if let some parent := r.parent? then
      children := children.modify parent ((row,r.store) :: ·)
    row := row ++ "_"
  let leaves := rows.filter fun (i,_,_) => children[i]!.isEmpty
  let projection := fun (f : Source.Formal) => leaves.findSome? fun (_,n,r) =>
    (r.paths.lookup f.name).map fun path => cuts.address f.name (String.intercalate "." (n :: path))
  -- Only the outer call chooses which capabilities to lend. Each
  -- generated worker passes those grants on by the callee's signature.
  let typeOf := callee.frame.withTypes id
  let quoteNames := !callee.frame.protectedSlots.isEmpty
  let mut args := []
  let mut kept := []
  let mut groups := []
  let mut carried := []
  for (field,arg) in fields.reverse do
    match field with
    | .slot f =>
      let address := projection f
      args := address.getD f.name :: args
      if address.isNone then kept := ({f with type := typeOf f},arg) :: kept
    | marker =>
      let token := frameKey marker
      args := token :: args
      groups := token :: groups
      carried := arg.get! :: carried
  let live := fun name ty => ({name,type := some ty,live := true} : Source.Formal)
  let mut inputs := leaves.map (fun (_,n,r) => (live n r.elem,some n)) ++ kept ++
    cuts.operands.map fun (name,v) => (live name "word",some v)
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
    let operands := if quoteNames then args.map SourceSlots.operandName else args
    let frame : ResidentFrame := ⟨r.elem,slots,operands,whole⟩
    if i == 0 then
      return some (callee,⟨inner,frame,r,rest.filterMap Prod.snd ++ carried⟩)
    inner := inner.push frame
    let index := n ++ "_index"
    args := [n,index] ++ rest.map (·.1.name) ++ groups
    inputs := rest ++ [(live n r.ty,some r.store),(live index "word",some r.index)]
  return none

end Vive.Surface.Frame
