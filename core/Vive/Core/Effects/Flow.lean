-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallSlots
import Vive.Core.Effects.Identity
import Vive.Core.CallEffects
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

private def Flow.needsOrder (f : Flow) : Bool :=
  !f.effects.all (·.wait == .immediate) && !f.effects.any (·.wait == .unknown)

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
  pc : Nat
  target : ProcInstance
  flow : Flow
  slots : List Nat
  preflight : Bool

private def Call.arguments (c : Call) (addresses : Addresses) (state : State) : State :=
  CallSlots.gatherFrom (getPlace addresses state) c.slots

private def Call.exits (c : Call) (addresses : Addresses) (state : State)
    (success refusal : α) : List (α × State) :=
  let args := c.arguments addresses state
  let apply (values : State) := Id.run do
    let mut r := state
    for i in c.slots, v in values do
      r := setPlace addresses r i (applyValue args c.pc v)
    return r
  let yes := c.flow.yes.map apply
  let no := c.flow.no.map apply
  let no := if c.preflight then some (no.elim state (merge state)) else no
  (yes.map (success,·)).toList ++ (no.map (refusal,·)).toList

/-- One resolved site per PC, shared by propagation and both projections. -/
private inductive Dispatch where
  | plain
  | call (worker : Call) (yes no : Nat)
  | join (site : Parallel.Site) (left right : Call)
  deriving Inhabited

private structure Program where
  q : CheckedProc
  addresses : Addresses
  dispatch : Array Dispatch

private def Program.next (p : Program) (pc : Nat) (state : State) : List (Nat × State) := Id.run do
  match p.dispatch[pc]! with
  | .join site left right =>
    let mut entries := [(site.unstarted,state)]
    for (x,middle) in left.exits p.addresses state true false do
      for (y,result) in right.exits p.addresses middle true false do
        entries := (site.continuation x y, result) :: entries
    return entries
  | .call c y n => return c.exits p.addresses state y n
  | .plain => match p.q.code[pc]! with
    | .ret .. | .fault => return []
    | .jump i => return [(i,state)]
    | .step op y n =>
      return (y,transfer p.addresses state op) :: (if op.canTakeFailure then [(n,state)] else [])

/-- Meet at every control-flow merge. A path whose origin changes is no
    longer evidence for an allowed effect or for releasing a known lock. -/
private partial def Program.states (p : Program) : Array (Option State) := Id.run do
  let mut seen := Array.replicate p.q.code.size none
  let mut pending := [(0,entry p.q.decl)]
  repeat
    let (pc,state) :: rest := pending | break
    pending := rest
    let mut current := state
    if let some old := seen[pc]! then
      if old == state then continue
      current := merge old state
      if old == current then continue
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

private def Call.events (c : Call) (values : State) :=
  c.flow.effects.map (Event.actual values c.pc)

private structure Projection where
  nodes : Array Node
  shared : Std.HashMap (ProcInstance × List Event) Nat := {}

/-- Repeated calls that observe the same handles share one protocol.
    A fresh identity retains the site, so separate opens never coalesce. -/
private def Projection.enter (out : Projection) (c : Call) (args : State) : Nat × Projection :=
  let key := (c.target, (c.events args).filter (·.wait != .immediate))
  let start := out.nodes.size
  let (known,shared) := out.shared.getThenInsertIfNew? key start
  match known with
  | some i => (i,⟨out.nodes,shared⟩)
  | none => (start,⟨out.nodes ++ c.flow.program args c.pc start,shared⟩)

private def Program.project (p : Program) (states : Array (Option State)) : Array Node := Id.run do
  let code := p.q.code
  let mut out : Projection := {nodes := Array.replicate code.size (.next [])}
  for h : pc in [:code.size] do
    let some values := states[pc]! | continue
    let enter (s : Projection) (c : Call) := s.enter c (c.arguments p.addresses values)
    let put (s : Projection) (n : Node) := {s with nodes := s.nodes.set! pc n}
    match p.dispatch[pc]! with
    | .join j left right =>
      let (l,first) := enter out left
      let (r,both) := enter first right
      out := put both (.join l r [j.both,j.leftOnly,j.rightOnly,j.neither,j.unstarted])
    | .call c y n =>
      if c.flow.waits.isEmpty then
        let edges := c.flow.edges y n ++ if c.preflight then [n] else []
        out := put out (.next edges.eraseDups)
      else
        let (i,s) := enter out c
        let call := Node.call i y n
        if c.preflight then
          out := {s with nodes := (s.nodes.set! pc (.next [n,s.nodes.size])).push call}
        else out := put s call
    | .plain => match code[pc] with
      | .ret ok => out := put out (.ret ok)
      | ins => out := put out (.next ins.successors.eraseDups)
  return compact out.nodes

private def Program.events (p : Program) (pc : Nat) (values : State) : List Event :=
  let worker (c : Call) := if c.flow.effects.isEmpty then [] else c.events (c.arguments p.addresses values)
  match p.dispatch[pc]! with
  | .call c .. => worker c
  -- Summarization prepends events, so visit the right worker first.
  | .join _ left right => worker right ++ worker left
  | .plain => match p.q.code[pc]!.nonblockingEffect? with
    | some (label,i) => [Event.mk label (atPath (getPlace p.addresses values i) []) .immediate .unknown ""]
    | none => []

private def Program.summarize (p : Program) (ordered : Bool) (states : Array (Option State)) : Flow := Id.run do
  let code := p.q.code
  let mut flow : Flow := {yes := none, no := none}
  let mut observed : Std.HashSet Event := {}
  for h : pc in [:code.size] do
    let some values := states[pc]! | continue
    if let .ret ok := code[pc] then
      let after := output p.q.decl values ok
      flow := if ok then {flow with yes := addExit flow.yes after}
        else {flow with no := addExit flow.no after}
    for e in p.events pc values do
      unless observed.contains e do
        observed := observed.insert e
        flow := {flow with effects := e :: flow.effects}
  if ordered && flow.needsOrder then return {flow with waits := p.project states}
  return flow

structure Context where
  program : Checked
  procs : Std.HashMap String CheckedProc
  isolation : CallRestrictions

private abbrev Inputs := List (ProcInstance × State)

private inductive Summary where
  | active
  | inferred (flow : Flow) (inputs : Inputs)
  | refused (why : String)

private abbrev Memo := Std.HashMap ProcInstance Summary
private abbrev Infer := ExceptT String (StateM Memo)

/-- Compose method inputs through ordinary calls, using the same states as
    the effect projection. A method starts a new body with its own choices. -/
private def Program.methodInputs (p : Program) (methods : MethodTable)
    (states : Array (Option State)) (memo : Memo) : Inputs := Id.run do
  let mut inputs : Std.HashSet (ProcInstance × State) := {}
  for dispatch in p.dispatch, state in states do
    let some state := state | continue
    let calls := match dispatch with
      | .plain => [] | .call c .. => [c] | .join _ left right => [left,right]
    for c in calls do
      let args := c.arguments p.addresses state
      if (methods.lookup c.target.name).isSome then
        inputs := inputs.insert (c.target,args)
      else if let some (.inferred _ nested) := memo[c.target]? then
        for (app,values) in nested do
          inputs := inputs.insert (app,values.map (applyValue args c.pc))
  return inputs.toList

private def programFor (q : CheckedProc) (bindings : TypeBindings.Env)
    (callee : ProcInstance → Infer Flow) : Infer Program := do
  let d := q.decl
  if d.capabilities.used then throw s!"unknown protocol effects of '{d.sourceName}'"
  let live := (← liftM q.bodyFlow).live
  let mut sites := Array.replicate q.code.size Dispatch.plain
  let mut joins := []
  for h : pc in [:live.size] do
    unless live[pc] do continue
    match q.code[pc]! with
    | .step .choice .. | .step (.protocol _) .. => throw s!"unknown protocol effects of '{d.sourceName}'"
    | .step (.call name types args windows) y n =>
      let target := ProcInstance.ofCall name types bindings
      let next ← callee target
      sites := sites.set! pc (.call ⟨pc,target,next,args,!windows.isEmpty⟩ y n)
    | .step .joinStart .. => joins := (← liftM (Parallel.site q pc)) :: joins
    | _ => pure ()
  for j in joins do
    let .call left .. := sites[j.leftPC]! | unreachable!
    let .call right .. := sites[j.rightYes]! | unreachable!
    sites := sites.set! j.gate (.join j left right)
  return ⟨q,Slot.addresses d.slots.toArray,sites⟩

/-- Erase types only where the whole transfer is independent of dispatch.
    Elsewhere keep the selected tuple, even for an isolated procedure. -/
private def Context.transferKey (ctx : Context) (i : ProcInstance) : ProcInstance :=
  if !i.types.isEmpty && !ctx.isolation.blocked.contains i.name && ctx.isolation.plainTransfer.get i.name
  then {i with types := []} else i

private def linkedFlow (ordered : Bool) (d : Proc) (w : LinkedCall) : Result Flow := do
  if let some f := w.resourceFlow then
    if ordered && f.waits.isEmpty && f.needsOrder then
      throw s!"opaque worker '{d.sourceName}' lacks its ordered interactions"
    return f
  if w.isolated then return unknown d w.readOnly
  throw s!"opaque worker '{d.sourceName}' lacks a resource effect summary"

/-- Solve returning paths on selected, event-free bodies. An unrelated
    override must neither exclude the selected cycle nor let different
    selections share an origin. Start with no exits; each new path adds
    an exit or removes information that no longer agrees. -/
private partial def recursiveTransfer (ordered : Bool) (ctx : Context) (root : ProcInstance) :
    Infer (Option Flow) := do
  let methods := ctx.program.methodReader ctx.procs.size
  let resolve := fun site => ctx.transferKey <$> methods.selectMethod site
  let memo ← get
  let fresh := fun i => !(memo[i]? matches some (.inferred ..))
  let children := fun (i : ProcInstance) => do
    let sites ← ctx.procs[i.name]!.calleesAt i.types
    return (← sites.mapM resolve).filter fresh
  let keys ← liftM <| Analysis.Reachable.reachableFromRoots [root] children
  let mut callers : Std.HashMap ProcInstance (List ProcInstance) := {}
  let mut pending := []
  for i in keys do
    let q := ctx.procs[i.name]!
    -- An isolated object has no body to iterate. Its checked summary
    -- is the same whether the enclosing call has already visited it or not.
    if let some (.linked w) := q.decl.nativeLeaf then
      let f ← liftM (linkedFlow ordered q.decl w)
      modify fun state => state.insert i (.inferred f [])
      continue
    if q.decl.nativeLeaf.isSome || q.code.any (·.nonblockingEffect?.isSome) then return none
    pending := i :: pending
    for child in ← liftM (children i) do
      callers := Analysis.prependRow callers (child,i)
  let empty : Flow := {yes := none, no := none}
  for i in pending do
    modify fun state => state.insert i (.inferred empty [])
  let read : ProcInstance → Infer Flow := fun i => do
    let some (.inferred flow _) := (← getThe Memo)[i]? | unreachable!
    pure flow
  let mut queued := Std.HashSet.ofList pending
  repeat
    let i :: rest := pending | break
    pending := rest
    queued := queued.erase i
    let q := ctx.procs[i.name]!
    let p ← programFor q (q.decl.params.zip i.types) fun site => do read (← liftM (resolve site))
    let flow := p.summarize false p.states
    let old ← read i
    if flow.yes == old.yes && flow.no == old.no then continue
    modify fun state => state.insert i (.inferred flow [])
    for caller in callers[i]?.getD [] do
      unless queued.contains caller do
        pending := caller :: pending
        queued := queued.insert caller
  return some (← read root)

private partial def analyze (ordered : Bool) (ctx : Context) (request : ProcInstance)
    (openBody := false) : Infer Flow := do
  let inst ← if openBody then pure request else liftM (ctx.program.selectMethod request)
  let key := if openBody then inst else ctx.transferKey inst
  match (← get)[key]? with
  | some (.inferred f _) => return f
  | some (.refused why) => throw why
  | some .active =>
    let d := (ctx.procs.get! inst.name).decl
    let verdict := if openBody then ctx.isolation.callEffect inst.name inst.types
      else ctx.isolation.writtenEffect ctx.program ctx.procs .isolated inst
    if verdict == .safe then
      unless openBody do
        if let some flow ← recursiveTransfer ordered ctx key then return flow
      return unknown d d.requiredReadOnly
    throw s!"recursive effects of '{d.sourceName}' are unresolved"
  | none => pure ()
  let q := ctx.procs.get! inst.name
  let d := q.decl
  modify fun memo => memo.insert key .active
  let finish := fun (f : Flow) (inputs : Inputs) => do
    modify fun (memo : Memo) => memo.insert key (.inferred f inputs)
    return f
  let callee := fun (target : ProcInstance) =>
    if openBody && (ctx.program.methods.lookup target.name).isSome then
      let decl := ctx.procs[target.name]!.decl
      pure (unknown decl decl.requiredReadOnly)
    else analyze ordered ctx target openBody
  try
    if let some (.linked w) := d.nativeLeaf then
      return ← finish (← liftM (linkedFlow ordered d w)) []
    let bindings := d.params.zip inst.types
    if d.nativeLeaf.isSome then
      let callback ← d.callback.mapM fun (name,types) => do
        let flow ← callee (.ofCall name types bindings)
        return (flow,ctx.procs[name]!.decl.args.length)
      return ← finish (← liftM (provider ordered q inst.types callback)) []
    let p ← programFor q bindings callee
    let states := p.states
    let f := p.summarize ordered states
    if openBody then return ← finish f (p.methodInputs ctx.program.methods states (← get))
    return ← finish f []
  catch e =>
    modify fun memo => memo.insert key (.refused e)
    throw e

def infer (ctx : Context) (inst : ProcInstance) (ordered := true) : Result Flow :=
  (analyze ordered ctx inst).run.run' {}

/-- For a source contract, stop at methods whose implementations have
    separate rows. Concrete admission always follows the selected body. -/
def body (ctx : Context) (call : ProcInstance) : Option (Flow × List (ProcInstance × State)) :=
  let (_,memo) := (analyze false ctx call true).run.run {}
  match memo[call]? with
  | some (.inferred f inputs) => some (f,inputs)
  | _ => none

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
