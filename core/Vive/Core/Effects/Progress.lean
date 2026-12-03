-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ResourceEffect
import Vive.Core.Result
import Vive.Analysis.Reachable
import Vive.ControlFlow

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

def orderEdges (code : Network C) (w : World C) : List (Identity × Identity) :=
  w.actors.flatMap fun (who,cursor) => match cursor with
    | .run pc => match code.head pc with
      | .act e .. => if e.wait == .lock && blocking e then
          (heldBy w.resources who).map fun id => (orderClass id,orderClass e.resource)
        else []
      | _ => []
    | _ => []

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
def quiet (m : Network C) (at_ : C) : Result (List C) :=
  match m.head at_ with
  | .silent [] => .error "a local path has no continuation"
  | .silent xs => .ok xs
  | .unknown why => .error why
  | _ => .ok []

def boundary (m : Network C) (at_ : C) : Option (Cursor C) :=
  match m.head at_ with
  | .silent .. | .unknown .. => none
  | _ => some (.run at_)

variable {C : Type} [DecidableEq C] [Hashable C]

def frontier (m : Network C) (at_ : C) : Result (List (Cursor C)) := do
  let reachable ← Analysis.Reachable.reachableFromRoots [at_] (quiet m)
  return reachable.filterMap (boundary m)

theorem frontier_exact (m : Network C) (success : frontier m at_ = .ok xs) :
    c ∈ xs ↔ ∃ b, Analysis.Reachable.Reach [at_] (quiet m) b ∧ boundary m b = some c := by
  obtain ⟨reached,walk,result⟩ := Result.bind_ok success
  cases Except.ok.inj result
  have exact_ := (Analysis.Reachable.reachableFromRoots_exact walk).2.1
  simp only [List.mem_filterMap,exact_]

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

def successors (code : Network C) (w : World C) : Result (List (World C)) := do
  let endpoints := w.actors.filterMap fun (_,cursor) => do
    let .run pc := cursor | none
    let .act e .. := code.head pc | none
    guard (e.wait matches .send | .receive | .closeSend | .closeReceive)
    return (e.resource, e.wait == .send || e.wait == .closeSend)
  if (Std.HashSet.ofList endpoints).size != endpoints.length then
    throw "concurrent uses of the same channel endpoint"
  collect (fun (who,c) => advance code w who c) w.actors

private def progressing (code : Network C) (w : World C) : Result (List (World C)) := do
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

def blockedChannel (code : Network C) (w : World C) : Bool :=
  w.actors.any fun (id,cursor) => match cursor with
  | .run pc => match code.head pc with
    | .act e .. => (e.wait == .send || e.wait == .receive) && ((event w.resources id e).toOption.any List.isEmpty)
    | _ => false
  | _ => false

/-- A third runnable worker cannot hide a channel deadlock. Reverse each
    blocked edge so a topological rank bounds the remaining waiting steps. -/
private def waitingEdges (code : Network C) (worlds : List (World C)) : List (World C × World C) :=
  (worlds.filter (blockedChannel code)).flatMap fun w =>
    let next := (successors code w).toOption.getD []
    (next.filter (blockedChannel code)).map (·,w)

private def checkOrders (code : Network C) (worlds : List (World C)) : Result Unit := do
  let orders := Std.HashSet.ofList (worlds.flatMap (orderEdges code))
  let some _ := rank? orders.toList | throw "cyclic lock order or locks that may alias"
  let some _ := rank? (waitingEdges code worlds) | throw "a channel wait can persist through a cycle"

def certify (code : Network C) : Result Unit := do
  let worlds ← Analysis.Reachable.reachableFromRoots [code.initial] (progressing code)
  checkOrders code worlds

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


variable {code : Network C}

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

private theorem visited (found : Analysis.Reachable.reachableFromRoots [code.initial] (progressing code) = .ok worlds)
    (history : Analysis.Reachable.Reach [code.initial] (successors code) w) :
    w ∈ worlds := by
  obtain ⟨_,exactly,closed⟩ := Analysis.Reachable.reachableFromRoots_exact found
  induction history with
  | root entry => exact (exactly _).2 (.root entry)
  | step _ taken selected prior =>
    obtain ⟨next,checked,included⟩ := closed _ prior
    have same := Except.ok.inj ((progressing_ok checked).1.symm.trans taken)
    subst next
    exact included _ selected

/-- The compressed state space of a certified network can be enumerated
    from its successors, including cycles. -/
theorem certified_states (admitted : certify code = .ok ()) :
    ∃ worlds, Analysis.Reachable.reachableFromRoots [code.initial] (successors code) = .ok worlds := by
  obtain ⟨_,found,_⟩ := Result.bind_ok admitted
  obtain ⟨states,roots,closed⟩ := Analysis.Reachable.admits_iff_finite_solution.mp ⟨_,found⟩
  apply Analysis.Reachable.admits_iff_finite_solution.mpr
  refine ⟨states,roots,fun w member => ?_⟩
  obtain ⟨xs,ok,next⟩ := closed w member
  exact ⟨xs,(progressing_ok ok).1,next⟩

/-- A finite history of enabled transitions in the projected resource
    machine ends either in completion or with a further enabled transition. -/
theorem progress (admitted : certify code = .ok ())
    (history : Analysis.Reachable.Reach [code.initial] (successors code) w) :
    ∃ xs, successors code w = .ok xs ∧ (complete w = true ∨ xs ≠ []) := by
  obtain ⟨worlds,found,_⟩ := Result.bind_ok admitted
  obtain ⟨xs,checked,_⟩ := (Analysis.Reachable.reachableFromRoots_exact found).2.2 w (visited found history)
  exact ⟨xs,progressing_ok checked⟩

/-- The same order covers all branches and all observed interleavings. -/
theorem lock_order (admitted : certify code = .ok ()) :
    ∃ rank : Identity → Nat, ∀ w,
      Analysis.Reachable.Reach [code.initial] (successors code) w →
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
    ∃ rank : World C → Nat, ∀ w next v,
      Analysis.Reachable.Reach [code.initial] (successors code) w →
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
