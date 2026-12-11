-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Identity
import Vive.Core.CallEffects.Restrictions
import Vive.Core.CallEffects.Sources
import Vive.Core.Instantiation.Callees
import Vive.Core.IR.ExitMasks
import Vive.Core.Parallel.Site

namespace Vive.Core.Effects

private def initial (i : Nat) (s : Slot) : Value :=
  if s.live then one (.input i []) else []

private def entry (d : Proc) : State :=
  d.args.toArray.mapIdx initial ++ Array.replicate d.locals.length []

private def merge (a b : State) := a.zipWith common b

/-- Common exit masks list every formal in declaration order. -/
private def allReturned : List Slot → List String → Bool
  | [], _ => true
  | slot :: args, name :: names => slot.name == name && allReturned args names
  | _, [] => false

private def output (d : Proc) (input : State) (success : Bool) : State :=
  let names := if success then d.yes else d.no
  if names.isEmpty then Array.replicate d.args.length []
  else if allReturned d.args names then input.extract 0 d.args.length
  else d.withExitMask success d.args.length fun live =>
    d.args.toArray.mapIdx fun i slot => if live slot.name then input[i]! else []

private def unknown (d : Proc) (kept : List Nat) : Flow :=
  let input := d.args.toArray.mapIdx fun i s =>
    if s.sharedReferenceInput || (s.ty.isScalar && kept.contains i) then initial i s else []
  {yes := some (output d input true), no := some (output d input false)}

private def Flow.edges (f : Flow) (yes no : Nat) : List Nat :=
  (if f.yes.isSome then [yes] else []) ++ (if f.no.isSome then [no] else [])

private def Flow.program (f : Flow) (args : State) (pc offset : Nat) : Array Node :=
  if f.waits.isEmpty then #[.next (f.edges (offset+1) (offset+2)),.ret true,.ret false]
  else f.waits.map (Node.rename (Event.actual args pc) (·+offset))

private def provider (ordered : Bool) (q : CheckedProc) (types : List Ty) (callback : Option (Flow × Nat)) : Result Flow := do
  let d := q.decl
  let some contract := d.providerEffect | throw s!"unknown provider effects of '{d.sourceName}'"
  let mut input := entry d
  let mut events := []
  let mut waits := #[]
  if let some (cb,count) := callback then
    -- Repeated invocations share the receiver and its bound descriptors.
    -- Remaining inputs originate inside the provider.
    let mut args := Array.replicate count ([] : Value)
    for i in [1:d.callbackWidth] do
      args := args.set! i input[i]!
    repeat
      args := args.set! 0 input[0]!
      let mut commonCtx := input[0]!
      for exit in cb.yes.toList ++ cb.no.toList do
        commonCtx := common commonCtx (applyValue args 0 exit[0]!)
      if commonCtx == input[0]! then break
      input := input.set! 0 commonCtx
    events := cb.effects.map (Event.actual args 0)
    if ordered && !cb.waits.isEmpty then
      -- Arbitrary callback invocation counts, including zero and refusal.
      unless contract.wait == .immediate do throw "provider and callback waits have unknown ordering"
      waits := #[.next [1,2,3],.ret true,.ret false,.call 4 0 0] ++ cb.program args 0 4
  let mut yes := output d input true
  if let some i := contract.slot then
    if contract.fresh then yes := yes.set! i (one (.fresh []))
  if let some event := contract.event d types input then
    events := event :: events
    if ordered && contract.wait != .immediate && contract.wait != .unknown then
      waits := #[.act event 1 2,.ret true,.ret false]
  return {yes := some yes,no := some (output d input false),effects := events,waits}

private structure Call where
  target : ProcInstance
  flow : Flow
  slots : List Nat
  preflight : Bool
  deriving Inhabited

private def Call.arguments (c : Call) (addresses : Addresses) (state : State) : State :=
  c.slots.toArray.map (getPlace addresses state)

private def Call.exits (c : Call) (addresses : Addresses) (state : State) (pc : Nat)
    (success refusal : α) : List (α × State) :=
  let args := c.arguments addresses state
  let apply (values : State) := Id.run do
    let mut r := state
    for i in c.slots, v in values do
      r := setPlace addresses r i (applyValue args pc v)
    return r
  let yes := c.flow.yes.map apply
  let no := c.flow.no.map apply
  let no := if c.preflight then some (no.elim state (merge state)) else no
  (yes.map (success,·)).toList ++ (no.map (refusal,·)).toList

private structure Program where
  q : CheckedProc
  addresses : Addresses
  calls : Std.HashMap Nat Call
  joins : Std.HashMap Nat Parallel.Site

private def Program.next (p : Program) (pc : Nat) (state : State) : List (Nat × State) := Id.run do
  match p.q.code[pc]! with
  | .ret .. | .fault => return []
  | .jump i => return [(i,state)]
  | .step .joinStart .. =>
    let some site := p.joins[pc]? | unreachable!
    let mut entries := [(site.unstarted,state)]
    for (x,middle) in (p.calls.get! site.leftPC).exits p.addresses state site.leftPC true false do
      for (y,result) in (p.calls.get! site.rightYes).exits p.addresses middle site.rightYes true false do
        entries := (site.continuation x y, result) :: entries
    return entries
  | .step (.call ..) y n =>
    return (p.calls.get! pc).exits p.addresses state pc y n
  | .step op y n =>
    return (y,transfer p.addresses state op) :: (if op.canTakeFailure then [(n,state)] else [])

/-- Meet at every control-flow merge. A path whose origin changes is no
    longer evidence for an allowed effect or for releasing a known lock. -/
private partial def Program.states (p : Program) : Array (Option State) := Id.run do
  let mut seen := Array.replicate p.q.code.size none
  let mut pending := [(0,entry p.q.decl)]
  while !pending.isEmpty do
    let (pc,state) := pending.head!
    pending := pending.tail!
    let old := seen[pc]!
    if old == some state then continue
    let current := old.elim state (merge · state)
    if old == some current then continue
    seen := seen.set! pc (some current)
    pending := p.next pc current ++ pending
  return seen

private def addExit (old : Option State) (value : State) : Option State :=
  some (old.elim value (merge · value))

/-- Contract deterministic local steps. Entry stays at index zero, all
    return sites with the same exit coincide, and local cycles stay cycles. -/
private def compact (nodes : Array Node) : Array Node := Id.run do
  -- Compact indices are strictly below the number of original nodes.
  let unseen := nodes.size
  let mut entry := Array.replicate nodes.size unseen
  let mut exits := #[unseen,unseen]
  let mut body := #[]
  for start in [:nodes.size] do
    if entry[start]! != unseen then continue
    let fresh := body.size
    let mut here := start
    while entry[here]! == unseen do
      entry := entry.set! here fresh
      match nodes[here]! with
      | .next [dst] => here := dst
      | .ret ok =>
        let prior := exits[ok.toNat]!
        if prior == unseen then exits := exits.set! ok.toNat fresh
        else entry := entry.set! here prior
      | _ => break
    -- Keep the reserved index at a new endpoint or cycle. Only paths
    -- ending at an earlier endpoint need to redirect their local steps.
    let dest := entry[here]!
    if dest == fresh then body := body.push nodes[here]!
    else
      let mut pc := start
      while pc != here do
        entry := entry.set! pc dest
        let .next [dst] := nodes[pc]! | unreachable!
        pc := dst
  return body.map (Node.rename id fun pc => entry[pc]!)

private def Program.sites (p : Program) (pc : Nat) : List Nat :=
  if let some j := p.joins[pc]? then [j.leftPC,j.rightYes]
  else if p.calls.contains pc then [pc] else []

private def Call.events (c : Call) (values : State) (site : Nat) :=
  c.flow.effects.map (Event.actual values site)

/-- Repeated calls that observe the same handles share one protocol.
    A fresh identity retains the site, so separate opens never coalesce. -/
private def Program.project (p : Program) (states : Array (Option State)) : Array Node := Id.run do
  let code := p.q.code
  let mut nodes := Array.replicate code.size (Node.next [])
  let mut shared : Std.HashMap (ProcInstance × List Event) Nat := {}
  for h : pc in [:code.size] do
    let some values := states[pc]! | continue
    let s := p.joins[pc]?
    let mut entries := #[]
    for i in p.sites pc do
      let c := p.calls.get! i
      if s.isNone && c.flow.waits.isEmpty then continue
      let args := c.arguments p.addresses values
      let key := (c.target, (c.events args i).filter (·.wait != .immediate))
      if let some index := shared[key]? then
        entries := entries.push index
      else
        entries := entries.push nodes.size
        shared := shared.insert key nodes.size
        nodes := nodes ++ c.flow.program args i nodes.size
    if let some j := s then
      nodes := nodes.set! pc (.join entries[0]! entries[1]! [j.both,j.leftOnly,j.rightOnly,j.neither,j.unstarted])
    else match code[pc] with
    | .step (.call ..) y n =>
      let c := p.calls.get! pc
      if let some i := entries[0]? then
        let node := Node.call i y n
        if c.preflight then nodes := (nodes.set! pc (.next [n,nodes.size])).push node
        else nodes := nodes.set! pc node
      else
        let edges := c.flow.edges y n ++ if c.preflight then [n] else []
        nodes := nodes.set! pc (.next edges.eraseDups)
    | .ret ok => nodes := nodes.set! pc (.ret ok)
    | ins => nodes := nodes.set! pc (.next ins.successors.eraseDups)
  return compact nodes

private def Program.summarize (p : Program) (ordered : Bool) : Flow := Id.run do
  let states := p.states
  let code := p.q.code
  let mut flow : Flow := {yes := none, no := none}
  let mut observed : Std.HashSet Event := {}
  for h : pc in [:code.size] do
    let some values := states[pc]! | continue
    if let .ret ok := code[pc] then
      let after := output p.q.decl values ok
      flow := if ok then {flow with yes := addExit flow.yes after}
        else {flow with no := addExit flow.no after}
    let mut events := []
    if let some (label,i) := code[pc].nonblockingEffect? then
      events := [Event.mk label (atPath (getPlace p.addresses values i) []) .immediate .unknown ""]
    for i in p.sites pc do
      let c := p.calls.get! i
      unless c.flow.effects.isEmpty do
        events := c.events (c.arguments p.addresses values) i ++ events
    for e in events do
      unless observed.contains e do
        observed := observed.insert e
        flow := {flow with effects := e :: flow.effects}
  if !ordered || flow.effects.all (·.wait == .immediate) || flow.effects.any (·.wait == .unknown) then return flow
  return {flow with waits := p.project states}

structure Context where
  program : Checked
  procs : Std.HashMap String CheckedProc
  isolation : CallRestrictions

private inductive Summary where
  | active
  | inferred (flow : Flow)
  | refused (why : String)

private abbrev Memo := Std.HashMap ProcInstance Summary
private abbrev Infer := ExceptT String (StateM Memo)

private partial def analyze (ordered : Bool) (ctx : Context) (request : ProcInstance) : Infer Flow := do
  let inst ← liftM <| ctx.program.selectMethod request
  match (← get)[inst]? with
  | some (.inferred f) => return f
  | some (.refused why) => throw why
  | some .active =>
    let d := (ctx.procs.get! inst.name).decl
    if ctx.isolation.callEffect inst.name inst.types == .safe then return unknown d d.requiredReadOnly
    throw s!"recursive effects of '{d.sourceName}' are unresolved"
  | none => pure ()
  let q := ctx.procs.get! inst.name
  let d := q.decl
  modify fun memo => memo.insert inst .active
  let build := do
    if let some (.linked w) := d.nativeLeaf then
      if let some f := w.resourceFlow then
        if ordered && f.waits.isEmpty && !f.effects.all (·.wait == .immediate) &&
            !f.effects.any (·.wait == .unknown) then
          throw s!"opaque worker '{d.sourceName}' lacks its ordered interactions"
        return f
      if w.isolated then return unknown d w.readOnly
      throw s!"opaque worker '{d.sourceName}' lacks a resource effect summary"
    let bindings := d.params.zip inst.types
    if d.nativeLeaf.isSome then
      let callback ← d.callback.mapM fun (name,types) => do
        let flow ← analyze ordered ctx (.ofCall name types bindings)
        return (flow,ctx.procs[name]!.decl.args.length)
      return ← liftM (provider ordered q inst.types callback)
    if d.capabilities.used then throw s!"unknown protocol effects of '{d.sourceName}'"
    let mut calls := {}
    let mut joins := {}
    for (ins,pc) in ← liftM q.reachable do
      match ins with
      | .step .choice .. | .step (.protocol _) .. => throw s!"unknown protocol effects of '{d.sourceName}'"
      | .step (.call name types args windows) .. =>
        let target := ProcInstance.ofCall name types bindings
        let next ← analyze ordered ctx target
        calls := calls.insert pc (Call.mk target next args !windows.isEmpty)
      | .step .joinStart .. => joins := joins.insert pc (← liftM (Parallel.site q pc))
      | _ => pure ()
    return Program.summarize ⟨q,Slot.addresses d.slots.toArray,calls,joins⟩ ordered
  try
    let f ← build
    modify fun memo => memo.insert inst (.inferred f)
    return f
  catch e =>
    modify fun memo => memo.insert inst (.refused e)
    throw e

def infer (ctx : Context) (inst : ProcInstance) (ordered := true) : Result Flow :=
  (analyze ordered ctx inst).run.run' {}

/-- Opaque packages publish effects independently of optional optimizer
    facts. Generic procedures are specialized from their mandatory bodies. -/
def published (ctx : Context) (roots : List String) : Std.HashMap String Flow := Id.run do
  if roots.isEmpty then return {}
  let isolation := ctx.isolation
  unless ctx.program.procs.any (fun q => q.decl.providerEffect.isSome ||
      (isolation.blocked.contains q.decl.name && q.code.any (·.nonblockingEffect?.isSome)) ||
      (match q.decl.nativeLeaf with | some (.linked w) => w.resourceFlow.isSome | _ => false)) do return {}
  let mut memo := {}
  let mut table := {}
  for name in roots do
    let q := ctx.procs.get! name
    if !q.decl.params.isEmpty || q.decl.isMethod then continue
    let (result,next) := (analyze true ctx ⟨name,[]⟩).run.run memo
    memo := next
    if let .ok f := result then table := table.insert name f
  return table

end Vive.Core.Effects
