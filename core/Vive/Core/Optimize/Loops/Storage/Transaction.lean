-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Flow

namespace Vive.Core.Loops.Storage

private abbrev Binding := SSA.Value
private abbrev Context := List (Nat × Incoming)
private abbrev SOp := Operation SSA.Binding SSA.Word

private def resolve (p : CheckedProc) (ctx : Context) : Nat → Binding → Binding
  | 0,v => v
  | n+1,v@(.param head _) => Id.run do
    let some e := ctx.lookup head | return v
    let u := incomingValue p head e v
    return if u == v then v else resolve p ctx n u
  | _,v => v

private def val (p : CheckedProc) (ctx : Context) (v : Binding) := resolve p ctx ctx.length v

private def opOf (p : CheckedProc) : Binding → Option SOp
  | .result pc _ true => do
    let .step op .. := (← p.graph.sites[pc]?).instruction | none
    return op
  | _ => none

private def binary (p : CheckedProc) (ctx : Context) (v : Binding) : Option (Bin × Binding × Binding) := do
  let .bin f _ a b ← opOf p (val p ctx v) | none
  return (f,val p ctx (← valueOf a),val p ctx (← valueOf b))

private def added (p : CheckedProc) (ctx : Context) (v a b : Binding) : Bool := Id.run do
  let some (.add,x,y) := binary p ctx v | return false
  let (a,b) := (val p ctx a,val p ctx b)
  return (x == a && y == b) || (x == b && y == a)

private def successorAddress (p : CheckedProc) (ctx : Context) (v mask i : Binding) : Bool := Id.run do
  let some (.add,a,b) := binary p ctx v | return false
  let idx := val p ctx i
  return (a == idx && added p ctx b mask (.literal 1)) ||
    (b == idx && added p ctx a mask (.literal 1))

private def bucket (p : CheckedProc) (ctx : Context) (v mask : Binding) : Bool := Id.run do
  let some (.band,a,b) := binary p ctx v | return false
  return a == val p ctx mask || b == val p ctx mask

private inductive Edit where
  | write (pc : Nat) (atIndex value : Binding)
  | occupy (pc : Nat) (index : Binding)
  | vacate (pc : Nat) (index : Binding)
  deriving Inhabited

private def editAt (pair : Pair) (pc : Nat) : SOp → Option Edit
  | .store a index value => do
    guard (a.home == pair.words)
    return .write pc (← valueOf index) (← valueOf value)
  | .sput a index _ => do
    guard (a.home == pair.cells)
    return .occupy pc (← valueOf index)
  | .stake a index _ => do
    guard (a.home == pair.cells)
    return .vacate pc (← valueOf index)
  | _ => none

/-- The three writes must run on the same successful path. Any other entry
into its interior, other heap effect or refused write disqualifies the group. -/
private def collect (p : Procedure) (pair : Pair) (last : Nat) : Option (Nat × List Edit × List Nat) := do
  let mut pc := last
  let mut edits := []
  let mut path := []
  for _ in [:p.body.code.size] do
    guard (!path.contains pc)
    path := pc :: path
    if let .step sop .. := p.body.graph.sites[pc]!.instruction then
      if let some e := editAt pair pc sop then
        edits := e :: edits
        if edits.length == 3 then return (pc,edits,path)
      else
        let .step op .. := p.body.code[pc]! | none
        guard (!touches op pair.words && !touches op pair.cells && !(op matches .call ..))
    let [(before,.success)] := p.incoming[pc]! | none
    pc := before
  none

private structure Write where
  pc : Nat
  address : Binding
  value : Binding

private structure Change where
  insert : Bool
  index : Binding
  a : Write
  b : Write

private def change (edits : List Edit) : Option Change := do
  let mut writes := []
  let mut cell := none
  for e in edits do
    match e with
    | .write pc a v => writes := ⟨pc,a,v⟩ :: writes
    | .occupy _ i => cell := some (true,i)
    | .vacate _ i => cell := some (false,i)
  let [b,a] := writes | none
  let (ins,i) ← cell
  return ⟨ins,i,a,b⟩

private def noWrites (p : Procedure) (pcs : List Nat) (slots : List Nat) :=
  pcs.all fun pc => match p.body.code[pc]! with
    | .step op .. => !(op matches .call ..) && slots.all fun i => !touches op i
    | _ => true

/-- Establish that a saved read is still the old value at the start of the
transaction. Reads after the slot insertion in a rehash see the same words. -/
private def readAt (p : Procedure) (ctx : Context) (history group : List Nat)
    (store : Nat) (address value : Binding) : Bool := Id.run do
  let .result read _ true := val p.body ctx value | return false
  let .step (.load _ s idx) .. := p.body.graph.sites[read]!.instruction | return false
  unless s.home == store && (valueOf idx).any (fun x => val p.body ctx x == val p.body ctx address) do return false
  if group.contains read then return noWrites p (group.takeWhile (· != read)) [store]
  let rest := history.dropWhile (· != read)
  return !rest.isEmpty && noWrites p rest.tail [store]

private structure ResultEdge where
  query : Probe
  callPC : Nat
  actualRoot : Nat
  ok : Bool

private def resultEdge (g : Program) (p : CheckedProc) (v : Binding) : Option ResultEdge := do
  let .result pc home ok := v | none
  let .step (.call name _ args []) .. := p.code[pc]! | none
  let probe ← (← g[name]?).probe
  guard probe.returnsEdge
  guard (args[probe.predecessor]? == some home)
  return ⟨probe,pc,← args[probe.root]?,ok⟩

/-- A predecessor learned by lookup applies only to the same record, before
any call or mutation can replace its fields. -/
private partial def retains (g : Program) (name : String) (slot : Nat) (seen : List String) : Bool := Id.run do
  let some p := g[name]? | return false
  if seen.contains name || p.body.decl.nativeLeaf.isSome then return false
  return p.body.code.all fun ins => match ins with
    | .step (.call callee _ args _) .. =>
      args.zipIdx.all fun (actual,formal) => actual != slot || retains g callee formal (name :: seen)
    | .step op .. => !touches op slot
    | _ => true

private def kept (g : Program) (p : Procedure) (pcs slots : List Nat) : Bool :=
  pcs.all fun pc => match p.body.code[pc]! with
    | .step (.call name _ args _) .. =>
      args.zipIdx.all fun (actual,formal) => !slots.contains actual || retains g name formal []
    | .step op .. => slots.all fun i => !touches op i
    | _ => true

private def sameRecord (g : Program) (p : Procedure) (history : List Nat) (s : Schema) (pair : Pair)
    (ctx : Context) (edge : ResultEdge) : Bool := Id.run do
  unless edge.query.schema == s do return false
  let before := history.takeWhile (· != edge.callPC)
  let some (borrow,root) := before.reverse.findSome? (fun pc => match p.body.code[pc]! with
    | .step (.borrow dst src ⟨false,[]⟩) .. => if dst == edge.actualRoot then some (pc,src) else none
    | _ => none) | return false
  let after := history.drop (before.length+1)
  let some opening := after.find? (fun pc => match p.body.code[pc]! with
    | .step (.unpack source _) .. => source == root
    | _ => false) | return false
  let .step (.unpack _ args) .. := p.body.graph.sites[opening]!.instruction | return false
  let some raw := fieldPair s args true | return false
  unless raw.cells == pair.cells && raw.words == pair.words &&
      val p.body ctx raw.mask == val p.body ctx pair.mask do return false
  let since := (after.dropWhile (· != opening)).tail
  return kept g p since [pair.words,pair.cells] &&
    kept g p (after.takeWhile (· != opening)) [root] &&
    kept g p (before.reverse.takeWhile (· != borrow)) [edge.actualRoot,root]

private def probeIndex (p : CheckedProc) (edge : ResultEdge) (v : Binding) : Bool := Id.run do
  let .step (.call _ _ args _) .. := p.code[edge.callPC]! | return false
  let some slot := args[edge.query.index]? | return false
  return edge.ok && v == .result edge.callPC slot true

private def checked (g : Program) (p : Procedure) (schema : Schema) (pair : Pair) (d : Change)
    (history group : List Nat) (ctx : Context) : Bool := Id.run do
  let body := p.body
  let aNext := successorAddress body ctx d.a.address pair.mask d.index
  unless aNext || successorAddress body ctx d.b.address pair.mask d.index do return false
  let (next,parent) := if aNext then (d.a,d.b) else (d.b,d.a)
  let prev := val body ctx parent.address
  let edge := (resultEdge g body prev).filter (sameRecord g p history schema pair ctx)
  unless bucket body ctx prev pair.mask || edge.isSome do return false
  if d.insert then
    unless added body ctx parent.value d.index (.literal 1) do return false
    return readAt p ctx history group pair.words prev next.value ||
      (val body ctx next.value == .literal 0 && edge.any (!·.ok))
  let some e := edge | return false
  return probeIndex body e (val body ctx d.index) &&
    readAt p ctx history group pair.words next.address parent.value

/-- Lookup results at a join depend on the particular incoming edge. Follow
the producer paths for this small transaction, replacing all phi operands
from the same edge together. Cyclic producers use the direct symbolic case. -/
private def paths (p : Procedure) (pc : Nat) (check : List Nat → Context → Bool) : Bool :=
  Id.run do
    let mut work : List (Nat × List Nat × Context) := [(pc,[],[])]
    for _ in [:8*p.body.code.size+1] do
      let (atPC,path,ctx) :: rest := work | return true
      work := rest
      if atPC == 0 then
        unless p.incoming[0]!.isEmpty && check path ctx do return false
      else
        if path.tail.contains atPC then return false
        for e in p.incoming[atPC]! do work := (e.1,e.1 :: path,(atPC,e) :: ctx) :: work
    return work.isEmpty

def transaction? (g : Program) (p : Procedure) (s : Schema) (pair : Pair) (last : Nat) : Option Nat := do
  let (first,edits,group) ← collect p pair last
  let d ← change edits
  let admit := fun history ctx => checked g p s pair d history group ctx
  guard (admit [] [] || paths p first admit)
  return first

end Vive.Core.Loops.Storage
