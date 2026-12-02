-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ResourceEffect
import Vive.Core.Result
import Vive.Analysis.Reachable
import Vive.ControlFlow

namespace Vive.Core.Effects.Progress

/-- The path from the root identifies an actor while a binary join is
    outstanding. A parent resumes only when both children have returned. -/
abbrev Actor := List Bool
abbrev Stack := List (Nat × Nat)

inductive Cursor where
  | run (pc : Nat) (stack : Stack)
  | join (pc : Nat) (stack : Stack)
  | done (ok : Bool)
  deriving Inhabited, DecidableEq, Hashable, Repr

structure Queue where
  sender : Bool := true
  receiver : Bool := true
  pending : Option String := none
  deriving Inhabited, DecidableEq, Hashable, Repr

structure World where
  actors : List (Actor × Cursor) := [([], .run 0 [])]
  held : List (Identity × Actor) := []
  created : List Identity := []
  channels : List (Identity × Queue) := []
  deriving Inhabited, DecidableEq, Hashable, Repr

def complete (w : World) : Bool :=
  w.actors matches [([], .done _)]

private def update (w : World) (id : Actor) (next : Cursor) : World :=
  {w with actors := w.actors.map fun (a,c) => (a,if a == id then next else c)}

private def heldBy (w : World) (actor : Actor) :=
  w.held.filterMap fun (resource,holder) => if holder.isPrefixOf actor then some resource else none

/-- Distinct input positions need not be distinct locks. In particular
    another invocation can supply these arguments in reverse order. Fresh
    creations alone establish distinct identities in the invocation. -/
private def orderClass : Identity → Identity
  | .input .. => .input 0 []
  | x => x

private def blocking (e : Event) := e.mode != .literal 0

def orderEdges (code : Array Node) (w : World) : List (Identity × Identity) :=
  w.actors.flatMap fun (who,cursor) => match cursor with
    | .run pc _ => match code[pc]! with
      | .act e .. => if e.wait == .lock && blocking e then
          (heldBy w who).map fun id => (orderClass id,orderClass e.resource)
        else []
      | _ => []
    | _ => []

private def event (w : World) (who : Actor) (e : Event) : Result (List (Bool × World)) := do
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

/-- Elide local steps between interactions. Every reachable alternative
    remains a separate scheduler choice, including refusal continuations. -/
private partial def frontier (code : Array Node) (pc : Nat) (stack : Stack) : List Cursor := Id.run do
  let mut todo := [(pc,stack)]
  let mut seen : Std.HashSet (Nat × Stack) := {}
  let mut out := []
  while !todo.isEmpty do
    let (at_,ctx) := todo.head!
    todo := todo.tail!
    if seen.contains (at_,ctx) then continue
    seen := seen.insert (at_,ctx)
    match code[at_]! with
    | .next edges => todo := edges.map (·,ctx) ++ todo
    | .call entry y n => todo := (entry,(y,n)::ctx) :: todo
    | .ret ok =>
      if let (y,n)::rest := ctx then todo := (if ok then y else n,rest) :: todo
      else out := .done ok :: out
    | _ => out := .run at_ ctx :: out
  return out.eraseDups

private def advance (code : Array Node) (w : World) (who : Actor) (c : Cursor) : Result (List World) := do
  let l := who ++ [true]
  let r := who ++ [false]
  match c with
  | .done _ =>
    if w.held.any (·.2 == who) then throw "worker returns while holding a lock"
    return []
  | .join gate stack =>
    let some (.done left) := w.actors.lookup l | return []
    let some (.done right) := w.actors.lookup r | return []
    let .join _ _ exits := code[gate]! | unreachable!
    let pc := exits[(if left then 0 else 2) + (if right then 0 else 1)]!
    let w := {w with actors := w.actors.filter fun (a,_) => a != l && a != r}
    return [update w who (.run pc stack)]
  | .run pc stack =>
    match code[pc]! with
    | .act e yes no =>
      return (← event w who e).map fun (ok,after) => update after who (.run (if ok then yes else no) stack)
    | .join left right exits =>
      let parent := update w who (.join pc stack)
      let started := {parent with actors := (l,.run left []) :: (r,.run right []) :: parent.actors}
      return [started,update w who (.run exits[4]! stack)]
    | _ => return (frontier code pc stack).map (update w who)

def successors (code : Array Node) (w : World) : Result (List World) := do
  let mut endpoints : Std.HashSet (Identity × Bool) := {}
  let mut next := []
  for (id,cursor) in w.actors do
    if let .run pc _ := cursor then
      if let .act e .. := code[pc]! then
        if e.wait matches .send | .receive | .closeSend | .closeReceive then
          let key := (e.resource, e.wait == .send || e.wait == .closeSend)
          if endpoints.contains key then throw "concurrent uses of the same channel endpoint"
          endpoints := endpoints.insert key
    next := (← advance code w id cursor) ++ next
  return next

private def progressing (code : Array Node) (w : World) : Result (List World) := do
  let next ← successors code w
  if complete w || !next.isEmpty then .ok next
  else .error "circular wait or unmatched channel operation"

/-- A topological order is accepted only if every dependency goes forward. -/
def ordered {α : Type} (edges : List (α × α)) (rank : α → Nat) : Bool :=
  edges.all fun (a,b) => rank a < rank b

def rank? {α : Type} [BEq α] [Hashable α] (edges : List (α × α)) : Option {rank : α → Nat // ordered edges rank} := do
  let mut ids : Std.HashMap α Nat := {}
  for (a,b) in edges do
    if !ids.contains a then ids := ids.insert a (ids.size+1)
    if !ids.contains b then ids := ids.insert b (ids.size+1)
  let mut graph := Array.replicate (ids.size+1) []
  graph := graph.set! 0 (List.range ids.size |>.map (·+1))
  for (a,b) in edges do graph := graph.modify (ids.get! a) (ids.get! b :: ·)
  let layout ← ControlFlow.reversePostorder? graph
  let rank := fun a => layout.position (ids.getD a 0)
  if valid : ordered edges rank then return ⟨rank,valid⟩
  none

def blockedChannel (code : Array Node) (w : World) : Bool :=
  w.actors.any fun (id,cursor) => match cursor with
  | .run pc _ => match code[pc]! with
    | .act e .. => (e.wait == .send || e.wait == .receive) && ((event w id e).toOption.any List.isEmpty)
    | _ => false
  | _ => false

/-- A third runnable worker cannot hide a channel deadlock. Reverse each
    blocked edge so a topological rank bounds the remaining waiting steps. -/
private def waitingEdges (code : Array Node) (worlds : List World) : List (World × World) :=
  (worlds.filter (blockedChannel code)).flatMap fun w =>
    let next := (successors code w).toOption.getD []
    (next.filter (blockedChannel code)).map (·,w)

private def checkOrders (code : Array Node) (worlds : List World) : Result Unit := do
  let orders := Std.HashSet.ofList (worlds.flatMap (orderEdges code))
  let some _ := rank? orders.toList | throw "cyclic lock order or locks that may alias"
  let some _ := rank? (waitingEdges code worlds) | throw "a channel wait can persist through a cycle"

def certify (code : Array Node) : Result Unit := do
  let worlds ← Analysis.Reachable.reachableFromRoots [({} : World)] (progressing code)
  checkOrders code worlds

def check (flow : Flow) : Result Unit := do
  if let some unknown := flow.effects.find? (·.wait == .unknown) then
    throw s!"unknown wait behavior of '{unknown.label}'"
  unless flow.waits.isEmpty do certify flow.waits


private theorem progressing_ok (ok : progressing code w = .ok xs) :
    successors code w = .ok xs ∧ (complete w = true ∨ xs ≠ []) := by
  unfold progressing at ok
  obtain ⟨next,taken,allowed⟩ := Result.bind_ok ok
  by_cases done : complete w = true
  · simp [done] at allowed
    subst xs
    exact ⟨taken,.inl done⟩
  · cases next with
    | nil => simp [done] at allowed
    | cons a b =>
      simp at allowed
      subst xs
      exact ⟨taken,.inr (by simp)⟩

private theorem visited (found : Analysis.Reachable.reachableFromRoots [({} : World)] (progressing code) = .ok worlds)
    (history : Analysis.Reachable.Reach [({} : World)] (successors code) w) :
    w ∈ worlds := by
  obtain ⟨_,exactly,closed⟩ := Analysis.Reachable.reachableFromRoots_exact found
  induction history with
  | root entry => exact (exactly _).2 (.root entry)
  | step _ taken selected prior =>
    obtain ⟨next,checked,included⟩ := closed _ prior
    have same := Except.ok.inj ((progressing_ok checked).1.symm.trans taken)
    subst next
    exact included _ selected

/-- A finite history of enabled transitions in the projected resource
    machine ends either in completion or with a further enabled transition. -/
theorem progress (admitted : certify code = .ok ())
    (history : Analysis.Reachable.Reach [({} : World)] (successors code) w) :
    ∃ xs, successors code w = .ok xs ∧ (complete w = true ∨ xs ≠ []) := by
  obtain ⟨worlds,found,_⟩ := Result.bind_ok admitted
  obtain ⟨xs,checked,_⟩ := (Analysis.Reachable.reachableFromRoots_exact found).2.2 w (visited found history)
  exact ⟨xs,progressing_ok checked⟩

/-- The same order covers all branches and all observed interleavings. -/
theorem lock_order (admitted : certify code = .ok ()) :
    ∃ rank : Identity → Nat, ∀ w,
      Analysis.Reachable.Reach [({} : World)] (successors code) w →
      ∀ edge ∈ orderEdges code w, rank edge.1 < rank edge.2 := by
  obtain ⟨worlds,found,checked⟩ := Result.bind_ok admitted
  unfold checkOrders at checked
  let edges := (Std.HashSet.ofList (worlds.flatMap (orderEdges code))).toList
  cases solved : rank? edges with
  | none => simp [edges] at solved; simp [solved,bind,Except.bind] at checked
  | some proof =>
    refine ⟨proof.val,fun w history edge member => ?_⟩
    have path := List.mem_flatMap.mpr ⟨w,visited found history,member⟩
    have present : edge ∈ edges := by simpa only [edges, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, Std.HashSet.contains_ofList, List.contains_iff_mem] using path
    simpa [ordered] using List.all_eq_true.mp proof.property edge present

/-- Every projected step during an uninterrupted channel wait decreases
    one natural number, independently of which worker was scheduled. -/
theorem channel_order (admitted : certify code = .ok ()) :
    ∃ rank : World → Nat, ∀ w next v,
      Analysis.Reachable.Reach [({} : World)] (successors code) w →
      successors code w = .ok next → v ∈ next →
      blockedChannel code w = true → blockedChannel code v = true → rank v < rank w := by
  obtain ⟨worlds,found,checked⟩ := Result.bind_ok admitted
  unfold checkOrders at checked
  cases solved : rank? (waitingEdges code worlds) with
  | none =>
    cases locks : rank? (Std.HashSet.ofList (worlds.flatMap (orderEdges code))).toList <;>
      simp [locks,solved,bind,Except.bind] at checked
  | some proof =>
    refine ⟨proof.val,fun w next v history taken selected before after => ?_⟩
    have present : (v,w) ∈ waitingEdges code worlds := by
      unfold waitingEdges
      refine List.mem_flatMap.mpr ⟨w,List.mem_filter.mpr ⟨visited found history,before⟩,?_⟩
      simp only [taken, Except.toOption, Option.getD_some]
      exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨selected,after⟩,rfl⟩
    simpa [ordered] using List.all_eq_true.mp proof.property (v,w) present

end Vive.Core.Effects.Progress
