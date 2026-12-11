-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ResourceEffect
import Vive.Core.Result
import Vive.Analysis.Reachable.Fold
import Vive.ControlFlow.Rank

namespace Vive.Core.Effects.Progress

/-- The path from the root identifies an actor while a binary join is
    outstanding. A parent resumes only when both children have returned. -/
abbrev Actor := List Bool
inductive Action (C : Type) where
  | silent (targets : List C)
  | act (event : Event) (yes no : C)
  | fork (left right unstarted : C)
  | ret (ok : Bool)
  | unknown (why : String)

/-- A cursor names a private activation. Only the scheduler can perform
    a visible transition, including the two outcomes of starting a fork. -/
structure Network (C : Type) where
  start : C
  head : C → Action C
  resume : C → Bool → C → Bool → C → Result C

inductive Cursor (C : Type) where
  | run (site : C)
  | join (site : C)
  | done (ok : Bool) (site : C)
  deriving DecidableEq, Hashable, Repr

structure Queue where
  sender : Bool := true
  receiver : Bool := true
  pending : Option String := none
  deriving Inhabited, DecidableEq, Hashable, Repr

structure Resources where
  held : List (Identity × Actor) := []
  created : List Identity := []
  channels : List (Identity × Queue) := []
  deriving Inhabited, DecidableEq, Hashable, Repr

abbrev Actors (C : Type) := List (Actor × Cursor C)

structure World (C : Type) where
  actors : Actors C
  resources : Resources := {}
  deriving Inhabited, DecidableEq, Hashable, Repr

def Network.initial (m : Network C) : World C := {actors := [([], .run m.start)]}

def complete (w : World C) : Bool :=
  w.actors matches [([], .done ..)]

def setActor (who : Actor) (next : Cursor C) : Actors C → Actors C
  | [] => []
  | (a,c)::rest => if who == a then (a,next)::rest else (a,c)::setActor who next rest

def update (w : World C) (id : Actor) (next : Cursor C) : World C :=
  {w with actors := setActor id next w.actors}

private def heldBy (w : Resources) (actor : Actor) :=
  w.held.filterMap fun (resource,holder) => if holder.isPrefixOf actor then some resource else none

/-- Distinct input positions need not be distinct locks. In particular
    another invocation can supply these arguments in reverse order. Fresh
    creations alone establish distinct identities in the invocation. -/
private def orderClass : Identity → Identity
  | .input .. => .input 0 []
  | x => x

private def blocking (e : Event) := e.mode != .literal 0

@[inline] def Network.event? (code : Network C) : Cursor C → Option Event
  | .run pc => match code.head pc with
    | .act e .. => some e
    | _ => none
  | _ => none

def orderEdges (code : Network C) (w : World C) : List (Identity × Identity) :=
  if w.resources.held.isEmpty then [] else
  w.actors.flatMap fun (who,cursor) => match code.event? cursor with
    | some e => if e.wait == .lock && blocking e then
        (heldBy w.resources who).map fun id => (orderClass id,orderClass e.resource)
      else []
    | none => []

def event (w : Resources) (who : Actor) (e : Event) : Result (List (Bool × Resources)) := do
  let id := e.resource
  let failed := [(false,w)]
  match e.wait with
  | .unknown => throw s!"unclassified wait '{e.label}'"
  | .immediate => return (true,w)::failed
  | .newLock | .open =>
    if w.created.contains id then throw "repeated creation lacks a unique live resource identity"
    let created := {w with created := id :: w.created}
    let after := if e.wait == .open then {created with channels := (id,{}) :: w.channels} else created
    return (true,after) :: failed
  | .lock =>
    unless e.mode matches .literal _ do throw "unknown lock wait mode"
    unless (id matches .input ..) || (w.created.contains id && (w.channels.lookup id).isNone) do
      throw "unknown lock identity"
    if (w.held.lookup id).isSome then
      return if blocking e then [] else failed
    return (true,{w with held := (id,who) :: w.held}) :: failed
  | .unlock =>
    unless w.held.lookup id == some who do throw "unlock does not match a lock held by this worker"
    return [(true,{w with held := w.held.filter (·.1 != id)})]
  | kind =>
    let some q := w.channels.lookup id | throw "a channel wait needs a known local open"
    let success := fun (next : Queue) =>
      [(true,{w with channels := w.channels.map fun (i,v) => (i,if i == id then next else v)})]
    if kind == .send || kind == .receive then
      unless e.mode matches .literal _ do throw "unknown channel wait mode"
      if blocking e && !(heldBy w who).isEmpty then throw "channel wait while holding a lock"
    let unavailable := if blocking e then [] else failed
    match kind with
    | .send =>
      unless q.sender do throw "send on a closed endpoint"
      if !q.receiver then return failed
      if q.pending.isSome then return unavailable
      return success {q with pending := some e.payload}
    | .receive =>
      unless q.receiver do throw "receive on a closed endpoint"
      if let some tag := q.pending then
        unless e.payload == tag do throw "channel payloads disagree"
        return success {q with pending := none}
      return if q.sender then unavailable else failed
    | .closeSend =>
      unless q.sender do throw "sender closed twice"
      return success {q with sender := false}
    | .closeReceive =>
      unless q.receiver do throw "receiver closed twice"
      return if q.pending.isSome then failed else success {q with receiver := false}
    | _ => unreachable!

/-- The silent closure contains every finite caller-local path, including
    paths through cycles. Stopping at a visible action preserves its order. -/
abbrev Action.quiet : Action C → Result (List C)
  | .silent [] => .error "a local path has no continuation"
  | .silent xs => .ok xs
  | .unknown why => .error why
  | _ => .ok []

abbrev Action.boundary (at_ : C) : Action C → Option (Cursor C)
  | .silent .. | .unknown .. => none
  | _ => some (.run at_)

def quiet (m : Network C) (at_ : C) := (m.head at_).quiet

def boundary (m : Network C) (at_ : C) := (m.head at_).boundary at_

variable {C : Type} [DecidableEq C] [Hashable C]

def frontier (m : Network C) (at_ : C) : Result (List (Cursor C)) :=
  Analysis.Reachable.collectFromRoots [at_] (fun b => (b,m.head b)) (fun r => r.2.quiet)
    (fun r => (r.2.boundary r.1).toList)

def spawn (w : World C) (who : Actor) (pc left right : C) : World C :=
  let parent := update w who (.join pc)
  {parent with actors := (who ++ [true],.run left) :: (who ++ [false],.run right) :: parent.actors}

def resume (w : World C) (who : Actor) (next : C) : World C :=
  let actors := w.actors.filter fun (a,_) => a != who ++ [true] && a != who ++ [false]
  update {w with actors} who (.run next)

def advance (code : Network C) (w : World C) (who : Actor) (c : Cursor C) : Result (List (World C)) := do
  let l := who ++ [true]
  let r := who ++ [false]
  match c with
  | .done .. =>
    if w.resources.held.any (·.2 == who) then throw "worker returns while holding a lock"
    return []
  | .join gate =>
    let some (.done left xs) := w.actors.lookup l | return []
    let some (.done right ys) := w.actors.lookup r | return []
    let at_ ← code.resume gate left xs right ys
    return [resume w who at_]
  | .run pc =>
    match code.head pc with
    | .act e yes no =>
      return (← event w.resources who e).map fun (ok,r) =>
        update {w with resources := r} who (.run (if ok then yes else no))
    | .fork left right refused =>
      return [spawn w who pc left right,update w who (.run refused)]
    | .ret ok => return [update w who (.done ok pc)]
    | .unknown why => throw why
    | .silent _ => return (← frontier code pc).map (update w who)

def collect (f : α → Result (List β)) : List α → Result (List β)
  | [] => .ok []
  | a::as => do return (← f a) ++ (← collect f as)

private def sharedEndpoint (code : Network C) : Actors C → Bool
  | [] | [_] => false
  | actors =>
    let endpoints := actors.filterMap fun (_,cursor) => do
      let e ← code.event? cursor
      match e.wait with
      | .send | .closeSend => some (e.resource,true)
      | .receive | .closeReceive => some (e.resource,false)
      | _ => none
    (Std.HashSet.ofList endpoints).size != endpoints.length

def successors (code : Network C) (w : World C) : Result (List (World C)) := do
  if sharedEndpoint code w.actors then throw "concurrent uses of the same channel endpoint"
  collect (fun (who,c) => advance code w who c) w.actors

def progressing (code : Network C) (w : World C) : Result (List (World C)) := do
  let next ← successors code w
  if complete w || !next.isEmpty then .ok next
  else
    -- Every boundary of a silent cursor would have contributed a successor.
    let localCycle := w.actors.any fun (_,c) => match c with
      | .run pc => (code.head pc matches .silent ..)
      | _ => false
    .error (if localCycle then "local cycle with no path to an interaction, fork or return"
      else "circular wait or unmatched channel operation")

def blockedChannel (code : Network C) (w : World C) : Bool :=
  !w.resources.channels.isEmpty && w.actors.any fun (id,cursor) =>
    (code.event? cursor).any fun e =>
      (e.wait == .send || e.wait == .receive) && (event w.resources id e).toOption.any List.isEmpty

structure Visit (C : Type) where
  world : World C
  channelSteps : List (World C)

/-- Only held locks and open channels can contribute order constraints.
    Keep the explored successors for channels so ranking needs no replay. -/
def visits (row : World C × Result (List (World C))) : List (Visit C) :=
  let w := row.1
  if w.resources.held.isEmpty && w.resources.channels.isEmpty then []
  else [⟨w,if w.resources.channels.isEmpty then [] else row.2.toOption.getD []⟩]

/-- Reverse each blocked edge so a rank bounds the remaining waiting steps,
    even when a third worker can still run. -/
def Visit.waits (code : Network C) (v : Visit C) : List (World C × World C) :=
  if blockedChannel code v.world then (v.channelSteps.filter (blockedChannel code)).map (·,v.world) else []

def lockEdges (code : Network C) (rows : List (Visit C)) :=
  (Std.HashSet.ofList (rows.flatMap fun v => orderEdges code v.world)).toList

def checkOrders (code : Network C) (rows : List (Visit C)) : Result Unit := do
  let some _ := ControlFlow.rank? (lockEdges code rows) | throw "cyclic lock order or locks that may alias"
  let some _ := ControlFlow.rank? (rows.flatMap (Visit.waits code)) | throw "a channel wait can persist through a cycle"

def certify (code : Network C) : Result Unit := do
  let rows ← Analysis.Reachable.collectFromRoots [code.initial]
    (fun w => (w,progressing code w)) Prod.snd visits
  checkOrders code rows

structure Location where
  pc : Nat
  stack : List (Nat × Nat)
  deriving DecidableEq, Hashable

/-- The compact wait graph published by a compiled package. -/
def projected (code : Array Node) : Network Location where
  start := ⟨0,[]⟩
  head := fun ⟨pc,stack⟩ => match code[pc]? with
    | some (.next targets) => .silent (targets.map (fun j => ⟨j,stack⟩))
    | some (.call n y z) => .silent [⟨n,(y,z)::stack⟩]
    | some (.ret ok) => match stack with
      | [] => .ret ok
      | (y,z)::rest => .silent [⟨if ok then y else z,rest⟩]
    | some (.act e y z) => .act e ⟨y,stack⟩ ⟨z,stack⟩
    | some (.join l r [_,_,_,_,unstarted]) => .fork ⟨l,[]⟩ ⟨r,[]⟩ ⟨unstarted,stack⟩
    | _ => .unknown "missing interaction or join outcome"
  resume := fun ⟨pc,stack⟩ l _ r _ => match code[pc]? with
    | some (.join _ _ [a,b,c,d,_]) =>
      .ok ⟨if l then (if r then a else b) else (if r then c else d),stack⟩
    | _ => .error "invalid join"

def check (flow : Flow) : Result Unit := do
  if let some unknown := flow.effects.find? (·.wait == .unknown) then
    throw s!"unknown wait behavior of '{unknown.label}'"
  unless flow.waits.isEmpty do certify (projected flow.waits)

end Vive.Core.Effects.Progress
