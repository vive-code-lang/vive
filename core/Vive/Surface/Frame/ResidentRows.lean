-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Fresh
import Vive.Surface.Frame.CallScope.Siblings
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
  identity : String := ""
  slots : List Source.Formal
  arguments : List String
  shared : Bool
  locals : Array (String × String) := #[]
  grants : Array (List String × List String) := #[]
  limits : Array (String × String × String) := #[]

private def markers (c : Callable) := c.frame.entry.filter fun | .slot _ => false | _ => true

def ResidentFrame.signature (frame : ResidentFrame) (callee : Callable) : Source.Signature :=
  let (ok,err) := callee.editorExits frame.slots
  let sig : Source.Signature := {entry := frame.slots.map relaySlot ++ markers callee,ok,err}
  if sig.protectedSlots.isEmpty then sig else sig.relabel SourceSlots.operandName

/-- The selected index replaces the first slot. Other literals follow
    the worker's order, including forwarded editable inputs. -/
def ResidentFrame.reads (frame : ResidentFrame) (i : Nat) :=
  i == 0 || frame.slots[i]?.any fun f => f.mode matches .read | .value

/-- A row extends its child's identity with changed argument positions,
    slot types and staged grants. The private row name follows its ordinal. -/
private def ResidentFrame.editorKey (frame : ResidentFrame) (head : String) (roles : List String)
    (ordinal : Nat) : String := Id.run do
  let root := frame.slots.head!.name
  let part (key x : String) :=
    if x.startsWith root then Identifier.appendComponent (key ++ "r") (x.extract root.endPos x.endPos)
    else key ++ Identifier.workerComponent x
  let mut key := s!"{head}e{ordinal}_{frame.arguments.length}_{frame.slots.length}_"
  let roles := roles.toArray
  for arg in frame.arguments, i in [:frame.arguments.length] do
    if roles[i]? != some arg then key := part (key ++ s!"a{i}_") arg
  for f in frame.slots, i in [:frame.slots.length] do
    let ty := f.type.getD "word"
    if ty != "word" then key := Identifier.appendComponent (key ++ s!"t{i}_") ty
  for (types,anchors) in frame.grants do
    key := (types ++ anchors).foldl part (key ++ "g")
  return key

/-- Children receive complete descriptors after the store and index.
    The innermost editor can check simple windows at the authored call. -/
private def ResidentFrame.lend (frame : ResidentFrame) (c : Callable) (calls : Callables)
    (shapes : RecordShapes) (place : String → String) (cuts : ResidentWindows) (child? : Option ResidentFrame) : ResidentFrame := Id.run do
  if cuts.bounds.isEmpty then return frame
  let (roles,skip) := match child? with
    | some child => (child.slots.tail.map Source.Field.slot,2)
    | none => (c.storageRoles,0)
  -- A role still naming its own slot already received its descriptor.
  -- Keep each new projection paired with its cut until the grant is issued.
  let members := (roles.zip (frame.arguments.drop skip)).zipIdx.filterMap fun ((role,src),i) => do
    let .slot f := role | none
    guard (f.name != src)
    return (i+skip, (f,src), ← cuts.bounds.lookup f.name)
  if members.isEmpty then return frame
  let (issued,frame) := if child?.isNone && members.tail.isEmpty then (#[],frame) else
    let types := Std.HashMap.ofList (frame.slots.map fun f => (f.name,f.type.getD "word"))
    let issue (loans args : List String) : StateM ResidentFrame (List String) := do
      let s ← get
      let dst := (List.range loans.length).map fun i =>
        Identifier.fresh types '_' s!"_frame{s.locals.size+i}"
      set {s with locals := s.locals ++ (dst.zip loans).toArray, grants := s.grants.push (loans,args ++ dst)}
      return dst
    let windows := (members.map (·.2.2)).toArray
    let stage := calls.lend (members.map (·.2.1)) (fun i _ => windows[i]?)
      (if child?.isSome then .grant else .call) place (fun name => pure (shapes.placeType? types name)) issue
      (fun f src a n => do return (← issue [f.type.get!] [s!"{src}[{a},{n}]"]).head!)
      (some fun w stop => modify fun (s : ResidentFrame) => {s with limits := s.limits.push (w.start,w.count,stop)})
    stage.run frame
  let mut args := frame.arguments.toArray
  for ((i,(_,src),w),j) in members.zipIdx do
    let dst := issued[j]?.getD src
    args := args.set! i (if dst == src then w.actual src else dst)
  return {frame with arguments := args.toList}

structure ResidentCall where
  inner : Array ResidentFrame
  outer : ResidentFrame
  receiver : ResidentRow
  state : List String

/-- The caller still holds the words that the editors will receive. -/
def ResidentCall.limits (plan : ResidentCall) (w : ResidentWindows) :=
  let actual := fun x => (w.operands.lookup x).getD x
  (plan.inner.push plan.outer).flatMap fun f =>
    f.limits.map fun (a,n,stop) => (actual a,actual n,actual stop)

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
def ResidentCall.layout? (rs : Array ResidentRow) (cuts : ResidentWindows) (shapes : RecordShapes)
    (place : String → String) (calls : Callables) (caller : Source.Signature) (target : String)
    (callee : Callable) (actuals : List String) : Option (Callable × ResidentCall) := Id.run do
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
    (r.paths.lookup f.name).map fun path => String.intercalate "." (n :: path)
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
  let proc? := calls.find? (Source.Targets.name target)
  let shared := proc?.isSome && callee.typeParams.isEmpty
  let mut roles := proc?.elim [] (fun proc => proc.storageRoles.map frameKey)
  let mut key := "call_" ++ Identifier.workerComponent target
  let mut inner := #[]
  for (i,n,r) in rows do
    let mut rest := inputs.tail
    if !children[i]!.isEmpty then
      let members := children[i]! ++ r.paths.map fun (k,fs) => (k,String.intercalate "." fs)
      rest := inputs.filter fun (f,_) => (members.lookup f.name).isNone
      args := args.map fun name => match members.lookup name with
        | none => name
        | some "" => n
        | some path => n ++ "." ++ path
    let slots := live n r.elem :: rest.map Prod.fst
    let frame : ResidentFrame := {slots,arguments := args,shared}
    let frame := frame.lend callee calls shapes place cuts inner.back?
    let frame := if quoteNames then {frame with arguments := frame.arguments.map SourceSlots.operandName} else frame
    key := frame.editorKey key roles i
    let frame := {frame with identity := key}
    if i == 0 then
      -- If a nested view edit keeps a result in local storage, leave its
      -- outer adapter local so Clang can elide copies of untouched fields.
      let forwarded := fun name => caller.entry.any fun | .slot f => !f.live && f.name == name | _ => false
      let captures := !inner.isEmpty && kept.any (fun (f,x) => !f.live && x.any (!forwarded ·)) &&
        (calls.storageType? r.ty matches some (.view ..))
      let outer := {frame with shared := shared && !captures}
      return some (callee,⟨inner,outer,r,rest.filterMap Prod.snd ++ carried⟩)
    inner := inner.push frame
    let index := n ++ "_index"
    args := [n,index] ++ rest.map (·.1.name) ++ groups
    roles := args
    inputs := rest ++ [(live n r.ty,some r.store),(live index "word",some r.index)]
  return none

end Vive.Surface.Frame
