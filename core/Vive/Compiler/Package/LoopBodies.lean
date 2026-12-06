-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.ImportBody
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Lanes.Helpers

namespace Vive.Compiler.Package
open Core

/-- Every step completes locally and the only exit is success. -/
@[inline] private def straightLine (p : CheckedProc) (empty : Bool) (accept : Op → Bool) : Bool := Id.run do
  for h : pc in [:p.code.size] do
    match p.code[pc] with
    | .ret true => return pc+1 == p.code.size && (empty || pc != 0)
    | .step op yes no =>
      unless yes == pc+1 && no == yes && accept op do return false
    | _ => return false
  return false

/-- A caller can see through a permutation of live places or the transport
    of one scalar through fields. Neither needs to compute a new value. -/
private def transparentTransfer (p : CheckedProc) : Bool :=
  let scalar := match p.decl.args with
    | [a, b] => a.live != b.live && (a.ty.isScalar || b.ty.isScalar)
    | _ => false
  straightLine p scalar fun
    | .move .. => true
    | .set _ (.reg _) | .pack _ [_] | .unpack _ [_]
    | .scalar _ (.project ..) | .scalar _ (.copy _) => scalar
    | _ => false

/-- A total scalar step can write scratch or a fresh result. -/
private def publishes (p : CheckedProc) (op : Op) : Bool :=
  match op with
  | .set d _ | .bin _ d .. | .select _ d .. | .countZeros _ d _
  | .scalar d (.integer ..) | .scalar d (.copy _) =>
    !op.mayFail && !p.decl.args[d]?.any (·.live)
  | _ => false

/-- Charge along each reachable path. Both comparison arms must fit
    the remaining budget. A forward jump issues no scalar operation. -/
private def scalarPath (p : CheckedProc) (pc budget : Nat) : Bool :=
  if h : pc < p.code.size then
    match p.code[pc] with
    | .ret ok => ok
    | .jump target => if pc < target then scalarPath p target budget else false
    | .step op yes no =>
      match budget with
      | 0 => false
      | rest+1 => match op with
        | .cmp .. | .boolEq .. => scalarPath p yes rest && scalarPath p no rest
        | _ => publishes p op && scalarPath p yes rest
    | _ => false
  else false
termination_by (budget,p.code.size - pc)
decreasing_by all_goals simp_wf <;> omega

/-- Exporting a single scalar expression can cost as much as computing it.
    Keep the usual placement for edits, cold code and native providers. -/
def scalarExpression (p : CheckedProc) : Bool :=
  !p.decl.cold && p.decl.nativeLeaf.isNone &&
  scalarPath p 0 ({} : Loops.Prices).call &&
  p.decl.args.countP (!·.live) == 1 && p.decl.slots.all (·.ty.isScalar)

/-- Estimate the extra work in an inlined body. Local word copies, lengths
    carried by byte arguments and loan cleanup need no new computation.
    Only literal expressions propagate as constants. -/
def importPrice (p : CheckedProc) : Option Nat := Id.run do
  if p.decl.cold then return none
  if let some leaf := p.decl.nativeLeaf then
    -- A direct C symbol contributes a call site. Its host supplies the
    -- body and the C compiler sees any implementation from a header.
    if leaf matches .external _ then return some 1
    return (Loops.Lanes.Helpers.ambientOperation? leaf).map fun _ => 1
  if transparentTransfer p || (Optimizer.ImportBody.insertion? p).isSome then return some 0
  let args := p.decl.args.toArray
  let mut folded : Std.HashSet Nat := {}
  let mut price := p.code.size
  for h : pc in [:p.code.size] do
    if p.code[pc] matches .ret _ then
      price := price - 1
      continue
    let .step op next _ := p.code[pc] | continue
    if next != pc+1 then continue
    let known : Arg → Bool
      | .lit _ => true
      | .reg i => match p.graph.valueAt? pc i with
        | some (.literal _) => true
        | some (.result atPc _ true) => folded.contains atPc
        | _ => false
    let constant := match op with
      | .set d a | .countZeros _ d a => d >= args.size && known a
      | .bin _ d a b => d >= args.size && known a && known b
      | _ => false
    if constant then folded := folded.insert pc
    let alias := match op with
      | .set d _ => d >= args.size
      | .len d i => d >= args.size && args[i]?.any (·.ty.isByteView)
      | .clear _ | .endLoans _ | .returnOctets .. => true
      | _ => false
    if constant || alias then price := price - 1
  return some (max price 1)

private structure Copies where
  localNames : Std.HashSet String := {}
  budget : Nat := 0

private def loopCalls (p : CheckedProc) : Array String := Id.run do
  let info := Loops.discover p
  if info.regions.isEmpty then return #[]
  let mut hot := #[]
  for h : pc in [:p.code.size] do
    if let .step (.call n ..) .. := p.code[pc] then
      if info.directOwners[pc]! < info.regions.size then hot := hot.push n
  return hot

structure ImportReads where
  prices : Std.HashSet String := {}
  bodies : Std.HashSet String := {}

/-- Copy owned callees together. An imported loop must also see its hot
    callees and their descendants, or its own object may optimize better.
    Commit the whole group only if the original caller can afford it. -/
private def Copies.include? (s : Copies) (graph : Std.HashMap String CheckedProc) (deps : CheckedProc → List String)
    (price : String → Option Nat) (boundaries : Std.HashSet String) (first : String) : StateM ImportReads (Option Copies) := do
  let mut state := s
  let mut pending := [(first, false)]
  let mut expanded : Std.HashSet String := {}
  while !pending.isEmpty do
    let (name, hot) := pending.head!
    pending := pending.tail!
    if expanded.contains name then continue
    if !hot && state.localNames.contains name then continue
    modify fun r => {r with prices := r.prices.insert name}
    let p := graph[name]!
    let some cost := price name | return none
    unless state.localNames.contains name do
      if cost > state.budget then return none
      state := ⟨state.localNames.insert name, state.budget - cost⟩
    let callees := deps p
    if hot then
      expanded := expanded.insert name
      pending := callees.map (·, true) ++ pending
    else if !callees.isEmpty then
      -- A same-size edit can move a call into or out of the loop even
      -- when this group ultimately fails to fit.
      modify fun r => {r with bodies := r.bodies.insert name}
      -- A copied body needs the same transparent callees as its own unit,
      -- even when it spent the last of the caller's budget.
      let owned := callees.filter fun n => !boundaries.contains n || price n == some 0
      pending := (loopCalls p).toList.map (·, true) ++ owned.map (·, false) ++ pending
  return some state

/-- Calls inside natural loops and their callees can share a compilation
    unit. Visibility permits Clang to inline but never relocates evaluation
    or changes the checked effects. Base the import budget on the original
    non-cold bodies in this unit, including helpers without loops. -/
def loopBodies (graph : Std.HashMap String CheckedProc) (deps : CheckedProc → List String)
    (price : String → Option Nat) (scalar : String → Bool) (boundaries : Std.HashSet String)
    (member : String) : StateM ImportReads (Std.HashSet String) := do
  let mut state : Copies := {}
  let mut pending := [member]
  let mut callers := #[]
  let mut hot := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if state.localNames.contains name then continue
    state := {state with localNames := state.localNames.insert name}
    let p := graph[name]!
    let callees := deps p
    pending := callees.filter (!boundaries.contains ·) ++ pending
    if p.decl.cold then continue
    state := {state with budget := state.budget + p.code.size}
    for callee in callees do
      if boundaries.contains callee && price callee == some 0 then
        state := {state with localNames := state.localNames.insert callee}
    if !callees.isEmpty then
      hot := hot ++ loopCalls p
      callers := callers.push p
  let original := state.localNames
  -- Breadth first gives direct loop calls priority over deeper wrappers.
  let mut seen : Std.HashSet String := {}
  let mut i := 0
  while i < hot.size && state.budget > 0 do
    let name := hot[i]!
    i := i+1
    if seen.contains name then continue
    seen := seen.insert name
    let p := graph[name]!
    modify fun r => {r with prices := r.prices.insert name}
    if p.decl.cold || p.decl.nativeLeaf.isSome then continue
    unless state.localNames.contains name do
      let some next ← state.include? graph deps price boundaries name | continue
      state := next
    let callees := deps p
    -- A copied wrapper can supply a literal to its own call. Its sites
    -- participate in the same residual budget as the original callers.
    if !original.contains name && !callees.isEmpty then callers := callers.push p
    hot := hot ++ callees.toArray
  if state.budget > 0 then
    let localNames := state.localNames
    let uses := ContextCalls.CallIndex.build callers.toList fun n => boundaries.contains n && !localNames.contains n
    for n in uses.order do
      if state.budget == 0 then break
      if state.localNames.contains n then continue
      let q := graph[n]!
      let some inputs := uses.supplied? q | continue
      modify fun r => {r with bodies := r.bodies.insert n}
      let some estimate := ContextCalls.leafPrice? q inputs state.budget | continue
      let charge := fun target => if target == n then some estimate else price target
      if let some next ← state.include? graph deps charge boundaries n then state := next
  -- Preserve every budgeted choice. These additional leaves have no callees.
  let mut copies := state.localNames
  for caller in state.localNames do
    let p := graph[caller]!
    if p.decl.cold then continue
    for n in deps p do
      if boundaries.contains n && !copies.contains n && scalar n then
        copies := copies.insert n
  return copies

/-- The loop import heuristic observes boundaries through membership. -/
theorem loopBodies_congr {a b : Std.HashSet String} (same : ∀ n, a.contains n = b.contains n) :
    loopBodies graph deps price scalar a member = loopBodies graph deps price scalar b member := by
  unfold loopBodies Copies.include?
  have pred : a.contains = b.contains := funext same
  simp only [pred]

end Vive.Compiler.Package
