-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.ContextCalls.Price
import Vive.Core.Optimize.ImportBody.Callees
import Vive.Core.Optimize.Loops.Info

namespace Vive.Compiler.Package
open Core

/-- Estimate the residual work of a straight-line transfer. Routing a
    value between fields adds no arithmetic. For a literal product, charge
    the stores in excess of the call and its first result store. -/
private def transferPrice? (p : CheckedProc) : Option Nat := do
  let literal : Bool := match p.decl.args with | [out] => !out.live | _ => false
  let scalar : Bool := match p.decl.args with
    | [a, b] => a.live != b.live && (a.ty.isScalar || b.ty.isScalar)
    | _ => false
  let mut stores := 0
  for h : pc in [:p.code.size] do
    match p.code[pc] with
    | .ret true =>
      guard (pc+1 == p.code.size && (scalar || pc != 0))
      return Loops.Work.units {stores} - Loops.Work.units {calls := 1, stores := 1}
    | .step op yes no =>
      guard (yes == pc+1 && no == yes)
      match op with
      | .move .. => pure ()
      | .set _ (.lit _) | .scalar _ (.boolSet _) | .scalar _ (.fromBits _ (.lit _)) =>
        guard literal
        stores := stores + 1
      | .pack _ fields => guard (literal || (scalar && (fields matches [_])))
      | .set _ (.reg _) | .unpack _ [_]
      | .scalar _ (.project ..) | .scalar _ (.copy _) => guard scalar
      | _ => none
    | _ => none
  none

/-- A primitive ambient leaf emits one host operation. Supplied formulas
    carry their own evaluation policy. -/
def primitiveAmbient : NativeLeaf → Bool
  | .ambient (.expression ..) | .ambient (.expressionCall ..) | .ambient (.expressionGroup ..) => false
  | .ambient _ => true
  | _ => false

/-- Estimate the work added to the caller. At entry an unchanged input
    can seed a scalar result without a selection. A copy on a later
    branch can determine which value the caller observes. -/
private def residualPrice (p : CheckedProc) : Nat := Id.run do
  let args := p.decl.args.toArray
  let seedsResult (pc d i : Nat) :=
    (args[d]?.any fun arg => !arg.live && arg.ty.isScalar) &&
    p.graph.heads[pc]! == 0 && (p.graph.valueAt? pc i matches some (.input _))
  let errors := deferredIndex fun _ => p.decl.yes.foldl Std.HashSet.erase (Std.HashSet.ofList p.decl.no)
  let refusalOnly (d : Nat) :=
    args[d]?.any fun arg => !arg.live && arg.ty.isScalar && errors.get.contains arg.name
  let mut folded : Std.HashSet Nat := {}
  let mut price := p.code.size
  for h : pc in [:p.code.size] do
    let terminal := match p.code[pc] with
      | .ret _ => true
      | .jump dst => (p.code[dst]? matches some (.ret _))
      | _ => false
    if terminal then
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
      | .set d (.reg i) => d >= args.size || seedsResult pc d i
      -- Price a literal published only on refusal like a temporary.
      -- The actual writes and drops stay in the checked body.
      | .set d (.lit _) | .drop d => refusalOnly d
      | .scalar d (.copy i) => seedsResult pc d i
      | .len d i => d >= args.size && args[i]?.any (·.ty.isByteView)
      -- A checked field of an incoming reference has a static offset.
      | .borrow _ src path =>
        path.indirect && !path.fieldsRev.isEmpty &&
          (args[src]?.any fun a => a.live && (a.ty matches .ref _)) &&
          (p.graph.valueAt? pc src matches some (.input _))
      | .clear _ | .endLoans _ | .returnOctets .. => true
      | _ => false
    if constant || alias then price := price - 1
  return max price 1

def importPrice (p : CheckedProc) (lookup : Bool) : Option Nat := Id.run do
  if p.decl.cold then return none
  if lookup then return some 1
  if let some leaf := p.decl.nativeLeaf then
    return if primitiveAmbient leaf || (leaf matches .external _) then some 1 else none
  if let some price := transferPrice? p then return some price
  if (Optimizer.ImportBody.insertion? p).isSome then return some 0
  return some (residualPrice p)

/-- One fresh scalar computed from scalar or shared inputs. -/
private def scalarQuery (p : CheckedProc) : Bool :=
  let args := p.decl.args
  args.countP (!·.live) == 1 &&
    args.all (fun a => a.ty.isScalar || (a.live && (a.ty matches .ref _)))

private structure Copies where
  localNames : Std.HashSet String := {}
  budget : Nat := 0

private def loopCalls (p : CheckedProc) : Array String := Id.run do
  let info := Loops.discover p
  if info.regions.isEmpty then return #[]
  let mut hot := #[]
  for h : pc in [:p.code.size] do
    if let .step (.call n ..) .. := p.code[pc] then
      if (info.owner? pc).isSome then hot := hot.push n
  return hot

private def knownWord? (p : CheckedProc) (pc : Nat) : Arg → Option Nat
  | .lit n => some n.toNat
  | .reg i => do
    let .literal n ← p.graph.valueAt? pc i | none
    pure n.toNat

private def fixedCount? (p : CheckedProc) (pc slot : Nat) : Option Nat := do
  let .result site _ true ← p.graph.valueAt? pc slot | none
  match p.code[site]! with
  | .step (.object (.lend _ _ (.fixed n _) _)) .. => pure n
  | .step (.object (.view _ _ _ count _)) ..
  | .step (.openSlice _ _ _ count) .. | .step (.openSpan _ _ _ count) .. => knownWord? p site count
  | .step (.openWindow w) .. => knownWord? p site w.count
  | _ => none

private abbrev Lengths := Array (Option Nat)

private def suppliedLengths (site : ContextCalls.Site) : Lengths := Id.run do
  let some args := site.args? | return #[]
  let p := site.caller
  let mut counts := args.toArray.map fun arg => fixedCount? p site.pc arg.home
  if let .step (.call _ _ _ windows) .. := p.code[site.pc]! then
    for w in windows do
      counts := counts.set! w.position (knownWord? p site.pc w.count)
  return counts

/-- Keep the greatest length of each descriptor bounded at every call. -/
private def fixedLengths (sites : List ContextCalls.Site) : Lengths := Id.run do
  let first :: rest := sites | return #[]
  let mut counts := suppliedLengths first
  for site in rest do
    if !counts.any Option.isSome then return #[]
    let next := suppliedLengths site
    counts := counts.mapIdx fun i n => do
      return max (← n) (← next[i]?.join)
  return counts

private def extentPrice? (q : CheckedProc) (lengths : Lengths) (price : Nat) : Option Nat := Id.run do
  let mut span := none
  for region in (Loops.discover q).regions do
    let pc := region.header
    let .step (.cmp .lt (.reg _) (.reg stop)) yes no := q.code[pc]! | continue
    unless region.contains yes && !region.contains no do continue
    let some (.result src _ true) := q.graph.valueAt? pc stop | continue
    let .step (.len _ slot) .. := q.code[src]! | continue
    let some (.input i) := q.graph.valueAt? src slot | continue
    let some n := lengths[i]?.join | continue
    span := some (max (span.getD 0) n)
  -- Charge the body and account for the growth over its original size if
  -- the host expands a counted traversal to one operation per element.
  return span.map fun n => max price (n - q.code.size)

structure ImportReads where
  prices : Std.HashSet String := {}
  bodies : Std.HashSet String := {}

/-- Facts that decide which bodies can share a native compilation unit. -/
structure ImportPolicy where
  graph : Std.HashMap String CheckedProc
  dependencies : CheckedProc → List String
  boundary : String → Bool
  price : String → Option Nat
  scalar : String → Bool
  covered : String → Bool
  singleUse : String → Bool
  localBody : String → Bool

namespace ImportPolicy

-- A covered table lowers to a read and two exits.
private def callees (policy : ImportPolicy) (p : CheckedProc) : List String :=
  if policy.covered p.decl.name then [] else policy.dependencies p

private def allowance (policy : ImportPolicy) (p : CheckedProc) : Nat :=
  if policy.covered p.decl.name then 3 else p.code.size

/-- Copy owned callees together. An imported loop must also see its hot
    callees and their descendants, or its own object may optimize better.
    Commit the whole group only if the original caller can afford it. -/
private def include? (policy : ImportPolicy) (s : Copies) (first : String)
    (price : String → Option Nat := policy.price)
    (family : Option (String → Bool) := none) : StateM ImportReads (Option Copies) := do
  let mut state := s
  let mut pending := [(first, false)]
  let mut expanded : Std.HashSet String := {}
  while !pending.isEmpty do
    let (name, hot) := pending.head!
    pending := pending.tail!
    if expanded.contains name then continue
    if !hot && state.localNames.contains name then continue
    modify fun r => {r with prices := r.prices.insert name}
    let p := policy.graph[name]!
    let some cost := price name | return none
    unless state.localNames.contains name do
      if cost > state.budget then return none
      state := ⟨state.localNames.insert name, state.budget - cost⟩
    let callees := policy.callees p
    if hot then
      expanded := expanded.insert name
      pending := callees.map (·, true) ++ pending
    else if !callees.isEmpty then
      -- A same-size edit can move a call into or out of the loop even
      -- when this group ultimately fails to fit.
      modify fun r => {r with bodies := r.bodies.insert name}
      -- A copied body needs the same transparent callees as its own unit,
      -- even when it spent the last of the caller's budget.
      -- The caller's source policy can make a newly eligible body free.
      if family.isSome then
        modify fun r => {r with prices := r.prices.insertMany callees}
      let owned := callees.filter fun n => !policy.boundary n || price n == some 0 || family.any (· n)
      pending := (loopCalls p).toList.map (·, true) ++ owned.map (·, false) ++ pending
  return some state

private structure UnitCalls where
  callers : Array CheckedProc
  soleTargets : Std.HashSet String
  loopSites : Std.HashMap String Nat

/-- Start with the unit's owned bodies. Every non-cold body contributes
    to the import budget, including helpers without loops. -/
private def loopImports (policy : ImportPolicy) (member : String) : StateM ImportReads (Copies × UnitCalls) := do
  let mut state : Copies := {}
  let mut pending := [member]
  let mut callers := #[]
  let mut sole : Std.HashSet String := {}
  let mut hot := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if state.localNames.contains name then continue
    state := {state with localNames := state.localNames.insert name}
    let p := policy.graph[name]!
    let callees := policy.callees p
    pending := callees.filter (!policy.boundary ·) ++ pending
    if p.decl.cold then continue
    state := {state with budget := state.budget + policy.allowance p}
    for callee in callees do
      if policy.boundary callee && policy.price callee == some 0 then
        state := {state with localNames := state.localNames.insert callee}
    if !callees.isEmpty then
      hot := hot ++ loopCalls p
      callers := callers.push p
      if let [target] := callees then sole := sole.insert target
  -- Count the original loop sites before the traversal adds indirect callees.
  let direct := hot.foldl (init := ({} : Std.HashMap String Nat)) fun counts name =>
    counts.insert name (counts.getD name 0 + 1)
  let original := state.localNames
  -- Breadth first gives direct loop calls priority over deeper wrappers.
  let mut seen : Std.HashSet String := {}
  let mut i := 0
  while i < hot.size && state.budget > 0 do
    let name := hot[i]!
    i := i+1
    if seen.contains name then continue
    seen := seen.insert name
    let p := policy.graph[name]!
    modify fun r => {r with prices := r.prices.insert name}
    if p.decl.cold || p.decl.nativeLeaf.isSome then continue
    unless state.localNames.contains name do
      let some next ← policy.include? state name | continue
      state := next
    let callees := policy.callees p
    -- A copied wrapper can supply a literal to its own call. Its sites
    -- participate in the same residual budget as the original callers.
    if !original.contains name && !callees.isEmpty then callers := callers.push p
    hot := hot ++ callees.toArray
  return (state, {callers, soleTargets := sole, loopSites := direct})

private structure Queries where
  multiple : Array String
  single : Array String

/-- Price bodies at their callers' literal inputs. Save scalar queries
    for a second attempt at ordinary prices. -/
private def literalImports (policy : ImportPolicy) (uses : ContextCalls.CallIndex)
    (start : Copies) : StateM ImportReads (Copies × Queries) := do
  let mut state := start
  let mut queries := #[]
  let mut singles := #[]
  for n in uses.order do
    if state.budget == 0 then break
    if state.localNames.contains n then continue
    let q := policy.graph[n]!
    let some inputs := uses.supplied? q | continue
    modify fun r => {r with bodies := r.bodies.insert n}
    -- A constant can remove a branch from a traversal even if a
    -- primitive remains in its loop. Each call counts as a step in
    -- the residual, and include? still charges every copied body.
    let targets := policy.callees q
    let loop := !targets.isEmpty && !(loopCalls q).isEmpty
    -- A traversal with calls needs the residual price computed below.
    if scalarQuery q && inputs.all (·.2 == 1) then
      if uses.sites.getD n [] matches [_] then
        if !loop then singles := singles.push n
      else queries := queries.push n
    if loop then
      modify fun r => {r with prices := r.prices.insertMany targets}
    -- A fixed, single-use worker can carry its owned implementations
    -- from the same file. Shared boundaries keep their ordinary price.
    let single := policy.singleUse n && (inputs matches [_])
    if single then modify fun r => {r with prices := r.prices.insert n}
    let owns := single && policy.localBody n
    let cheap := fun t => owns || loop && (policy.price t).any (· ≤ 1)
    let budget := if owns then policy.allowance q else state.budget
    let some estimate := ContextCalls.residualPrice? q inputs budget cheap | continue
    let eligible := fun t =>
      let d := policy.graph[t]!.decl
      !d.cold && d.origin == q.decl.origin && (!policy.boundary t || policy.localBody t)
    let charge := fun t =>
      if owns && eligible t && (!policy.boundary t || policy.singleUse t) then some 0
      else if t == n then some estimate else policy.price t
    let family := if owns then some eligible else none
    let mut group := state
    if owns then
      let members := (Analysis.Reachable.reachableFromRoots [n] fun a =>
        .ok ((policy.callees policy.graph[a]!).filter fun t => !policy.boundary t)).toOption.getD []
      modify fun r => {r with bodies := r.bodies.insertMany members}
      let count := members.foldl (fun k a =>
        let body := policy.graph[a]!
        if body.decl.cold then k else k + policy.allowance body) 0
      group := {state with budget := count}
    if let some next ← policy.include? group n charge family then
      state := if owns then {next with budget := state.budget} else next
  return (state, {multiple := queries, single := singles})

/-- Import a leaf traversal when every caller bounds its descriptor. -/
private def boundedImports (policy : ImportPolicy) (uses : ContextCalls.CallIndex)
    (start : Copies) : StateM ImportReads Copies := do
  let mut state := start
  for n in uses.order do
    if state.budget == 0 then break
    if state.localNames.contains n then continue
    let lengths := fixedLengths (uses.sites.getD n [])
    if !lengths.any Option.isSome then continue
    modify fun r => {r with prices := r.prices.insert n}
    let some cost := policy.price n | continue
    if cost > state.budget then continue
    modify fun r => {r with bodies := r.bodies.insert n}
    let q := policy.graph[n]!
    unless (policy.callees q).isEmpty do continue
    let some cost := extentPrice? q lengths cost | continue
    if cost ≤ state.budget then
      state := ⟨state.localNames.insert n, state.budget - cost⟩
  return state

/-- Native callers can fold fixed keys into masks or field reads.
    Different literal tuples share one implementation in this unit. -/
private def queryImports (policy : ImportPolicy) (uses : ContextCalls.CallIndex) (sole : Std.HashSet String)
    (queries : Queries) (start : Copies) : StateM ImportReads Copies := do
  let mut state := start
  let charge := fun t => if policy.boundary t && !policy.localBody t then none else policy.price t
  for n in queries.multiple ++ (queries.single.filter sole.contains) do
    if state.budget == 0 then break
    if state.localNames.contains n then continue
    if let some next ← policy.include? state n charge (some (fun _ => true)) then
      state := next
  -- One final group may cover all remaining targets of the unit.
  if state.budget > 0 && !queries.single.isEmpty then
    let missing := uses.order.filter (fun n => !state.localNames.contains n && !policy.scalar n)
    for n in queries.single do
      if state.localNames.contains n then continue
      if let some next ← policy.include? state n charge (some (fun _ => true)) then
        let added := next.localNames.size - state.localNames.size
        if added >= missing.size && missing.all next.localNames.contains then
          state := next
          break
  return state

/-- Add scalar leaves without disturbing any budgeted choice. -/
private def scalarImports (policy : ImportPolicy) (direct : Std.HashMap String Nat)
    (state : Copies) : StateM ImportReads (Std.HashSet String) := do
  let mut copies := state.localNames
  for caller in state.localNames do
    let p := policy.graph[caller]!
    if p.decl.cold then continue
    let callees := policy.callees p
    for n in callees do
      if policy.boundary n && !copies.contains n && policy.scalar n then
        copies := copies.insert n
    -- Give a scalar body the cost of the extra call frames it replaces.
    -- A loop can use this same helper through each call to its wrapper.
    if let n :: t :: rest := callees then
      if n == t && rest.all (· == n) && policy.boundary n && !copies.contains n &&
          p.decl.slots.all (·.ty == .word) then
        let sites := direct.getD caller 0 * (rest.length + 2)
        if sites > 1 then
          modify fun r => {r with bodies := r.bodies.insert n}
          if Optimizer.ImportBody.sharedExpression policy.graph[n]! (sites - 1) then
            copies := copies.insert n
  return copies

/-- Choose copies in priority order. Visibility permits native inlining
    without relocating evaluation or changing the checked effects. -/
def copies (policy : ImportPolicy) (member : String) : StateM ImportReads (Std.HashSet String) := do
  let (initial, calls) ← policy.loopImports member
  -- Cold and terminal bodies have no import sites.
  if calls.callers.isEmpty then return initial.localNames
  let mut state := initial
  if state.budget > 0 then
    let localNames := state.localNames
    let uses := ContextCalls.CallIndex.build calls.callers.toList fun n => policy.boundary n && !localNames.contains n
    let (literals, queries) ← policy.literalImports uses state
    let bounded ← policy.boundedImports uses literals
    state ← policy.queryImports uses calls.soleTargets queries bounded
  policy.scalarImports calls.loopSites state

end ImportPolicy
end Vive.Compiler.Package
