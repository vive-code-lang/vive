-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Identity
import Vive.Core.CallEffects
import Vive.Core.Parallel.Site

namespace Vive.Core.Effects

private def entry (d : Proc) : State :=
  d.slots.toArray.mapIdx fun i s =>
    if s.live && i < d.args.length then one (.input i []) else []

private def merge (a b : State) := a.zipWith common b

private def output (d : Proc) (input : State) (success : Bool) : State :=
  d.args.toArray.mapIdx fun i slot => if d.liveOnExit success slot then input[i]! else []

private def unknown (q : CheckedProc) (kept : List Nat) : Flow := Id.run do
  let input := (entry q.decl).mapIdx fun i v =>
    let s := q.decl.slots[i]!
    if s.sharedReferenceInput || (s.ty.isScalar && kept.contains i) then v else []
  return {yes := some (output q.decl input true), no := some (output q.decl input false)}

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
    -- The provider may invoke its callback repeatedly. Only the context
    -- comes from this caller; the other inputs originate inside the provider.
    let mut args := Array.replicate count ([] : Value)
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
    let fresh := contract.wait == .newLock || contract.wait == .open
    if fresh then yes := yes.set! i (one (.fresh []))
    let resource := if fresh then Identity.fresh [] else atPath input[i]! []
    let mode := contract.mode.elim (.literal 1) fun j => atPath input[j]! []
    let payload := if ["channel.select","channel.offer"].contains contract.effect then "choice" else
      (d.args.findSome? fun slot => match slot.ty.subst (d.params.zip types) with
        | .buf t => some t.spelling | _ => none).getD "word"
    let event : Event := ⟨contract.effect,resource,contract.wait,mode,payload⟩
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

private def Call.exit (c : Call) (addresses : Addresses) (state : State)
    (pc : Nat) (success : Bool) : Option State := Id.run do
  let args := c.arguments addresses state
  let mut after := none
  if let some values := if success then c.flow.yes else c.flow.no then
    let mut r := state
    for i in c.slots, v in values do
      r := setPlace addresses r i (applyValue args pc v)
    after := some r
  if !success && c.preflight then return some (after.elim state (merge state))
  return after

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
    for x in [true,false] do
      let some middle := (p.calls.get! site.leftPC).exit p.addresses state site.leftPC x | continue
      for y in [true,false] do
        let some result := (p.calls.get! site.rightYes).exit p.addresses middle site.rightYes y | continue
        entries := (site.continuation x y, result) :: entries
    return entries
  | .step (.call ..) y n =>
    let call := p.calls.get! pc
    return [(y,true),(n,false)].filterMap fun (dst,ok) =>
      (call.exit p.addresses state pc ok).map (dst,·)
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
  let mut entry := Array.replicate nodes.size none
  let mut exits : Array (Option Nat) := #[none,none]
  for start in [:nodes.size] do
    let mut here := start
    let mut trail := []
    while entry[here]!.isNone do
      entry := entry.set! here (some here)
      match nodes[here]! with
      | .next [dst] =>
        trail := here :: trail
        here := dst
      | .ret ok =>
        let dest := exits[ok.toNat]!.getD here
        entry := entry.set! here (some dest)
        exits := exits.set! ok.toNat (some dest)
      | _ => break
    for i in trail do entry := entry.set! i entry[here]!
  let mut index : Std.HashMap Nat Nat := {}
  let mut body := #[]
  for target in entry do
    let i := target.get!
    unless index.contains i do
      index := index.insert i body.size
      body := body.push nodes[i]!
  return body.map (Node.rename id fun pc => index.get! entry[pc]!.get!)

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

private abbrev Memo := Std.HashMap ProcInstance (Result Flow)
private abbrev Infer := ExceptT String (StateM Memo)

private partial def analyze (ordered : Bool) (ctx : Context) (request : ProcInstance) : Infer Flow := do
  let inst ← liftM <| ctx.program.selectMethod request
  if let some result := (← get)[inst]? then return ← liftM result
  let q := ctx.procs.get! inst.name
  let d := q.decl
  let isolated := ctx.isolation.callEffect inst.name inst.types == .safe
  let fallback := if isolated then .ok (unknown q d.requiredReadOnly)
                  else .error s!"recursive effects of '{d.sourceName}' are unresolved"
  modify fun memo => memo.insert inst fallback
  let build := do
    if let some (.linked w) := d.nativeLeaf then
      if let some f := w.resourceFlow then
        if ordered && f.waits.isEmpty && !f.effects.all (·.wait == .immediate) &&
            !f.effects.any (·.wait == .unknown) then
          throw s!"opaque worker '{d.sourceName}' lacks its ordered interactions"
        return f
      if w.isolated then return unknown q w.readOnly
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
    modify fun memo => memo.insert inst (.ok f)
    return f
  catch e =>
    modify fun memo => memo.insert inst (.error e)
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
