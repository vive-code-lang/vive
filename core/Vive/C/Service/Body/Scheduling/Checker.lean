-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Resolution
import Vive.C.Service.Body.Scheduling.Frontier

/-!
# A finite search for all-order resolution

Expand every possible turn of every state in a frontier. Identical
whole states share their next expansion. Every quiet state must
satisfy the chosen observation. The supplied bound counts expansion
layers and controls search cost.
-/
namespace Vive.C.Service.Body.Scheduling


open Runtime.Service (RunOptions)
variable (defs : Definitions) (cfg : RunOptions) (started : Starts) (goal : Goal)

@[inline] private def Node.expandIf (passed : Bool) (node : Node) : Option (List State) :=
  if passed then do
    let xs ← node.expand cfg
    if xs.isEmpty && !goal.finish node.state then none else some xs
  else none

def Node.inspect (node : Node) : Option (List State) :=
  node.expandIf cfg goal (goal.always node.state)

theorem Node.inspect_events {node : Node} (same : node.events c = node.events d) :
    node.inspect c goal = node.inspect d goal := by
  simp only [Node.inspect,Node.expandIf,Node.expand,same]

private def gather (read : Node → Option (List State)) : List Node → Option (List State)
  | [] => some []
  | node::rest => do
    let moves ← read node
    let more ← gather read rest
    return moves ++ more

def layer (work : List Node) := gather (Node.inspect cfg goal) work

theorem layer_cons : layer cfg goal (node::rest) = (do
    let moves ← node.inspect cfg goal
    let more ← layer cfg goal rest
    return moves ++ more) := rfl

/-- A reader may use a node's deferred turns to check the incoming
    state. On constructed nodes it must give the original invariant. -/
structure Reader (defs : Definitions) (started : Starts) (goal : Goal) where
  test : Node → Bool
  valid : ∀ s, test (Node.ofState defs started s) = goal.always s

def Reader.direct {defs started goal} : Reader defs started goal :=
  ⟨fun node => goal.always node.state,fun _ => rfl⟩

def Reader.check {defs started goal} (r : Reader defs started goal) (c : RunOptions) (work : List Node) :=
  gather (fun n => n.expandIf c goal (r.test n)) work

theorem Reader.agrees {defs started goal} (r : Reader defs started goal) (c : RunOptions) (states : List State) :
    r.check c (states.map (Node.ofState defs started)) =
      layer c goal (states.map (Node.ofState defs started)) := by
  unfold Reader.check layer
  induction states with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons,gather,r.valid,ih]
    rfl

def breadth : List State → Nat
  | [] => 0
  | s::rest => max s.1.width (breadth rest)

theorem width_le (member : s ∈ states) : s.1.width ≤ breadth states := by
  induction states with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp member with rfl | seen
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih seen) (Nat.le_max_right _ _)

def search : Nat → List State → Option Nat
  | _,[] => some 0
  | 0,_ => none
  | k+1,states => do
    let next ← layer cfg goal (states.map (Node.ofState defs started))
    let cost ← search k (unique next)
    return breadth states + cost

variable {defs cfg started goal}

/-- A weaker invariant or final observation preserves a successful search. -/
def Goal.Relaxes (after before : Goal) :=
  (∀ s, before.always s → after.always s) ∧ ∀ s, before.finish s → after.finish s

theorem Goal.Relaxes.refl (goal : Goal) : goal.Relaxes goal := ⟨fun _ h => h,fun _ h => h⟩

private theorem Node.inspected {node : Node} :
    node.inspect cfg goal = some xs ↔
      goal.always node.state ∧ node.expand cfg = some xs ∧ (xs = [] → goal.finish node.state) := by
  unfold Node.inspect Node.expandIf
  cases goal.always node.state <;> simp
  cases node.expand cfg with
  | none => simp
  | some moves => cases moves <;> cases xs <;> simp

private theorem Node.relax {before after : Goal} (h : after.Relaxes before)
    (ok : Node.inspect cfg before node = some xs) : Node.inspect cfg after node = some xs := by
  obtain ⟨safe,moves,done⟩ := Node.inspected.mp ok
  exact Node.inspected.mpr ⟨h.1 _ safe,moves,fun empty => h.2 _ (done empty)⟩

theorem Goal.Relaxes.layer {before after : Goal} (h : after.Relaxes before)
    (ok : layer cfg before work = some xs) : layer cfg after work = some xs := by
  induction work generalizing xs with
  | nil => exact ok
  | cons node rest ih =>
    obtain ⟨head,passed,more⟩ := Option.bind_eq_some.mp ok
    obtain ⟨tail,rest_,out⟩ := Option.bind_eq_some.mp more
    simp only [Scheduling.layer_cons,Node.relax h passed,ih rest_]
    exact out

theorem Goal.Relaxes.search (h : after.Relaxes before)
    (hit : search defs cfg started before fuel states = some k) :
    search defs cfg started after fuel states = some k := by
  induction fuel generalizing states k with
  | zero => cases states <;> exact hit
  | succ fuel ih =>
    cases states with
    | nil => exact hit
    | cons s states =>
      obtain ⟨next,step,tail⟩ := Option.bind_eq_some.mp hit
      obtain ⟨cost,ran,out⟩ := Option.bind_eq_some.mp tail
      simp only [Scheduling.search,h.layer step,bind,Option.bind,ih ran]
      exact out

private theorem layer_moves {states : List State} (hit : layer cfg goal (states.map (Node.ofState defs started)) = some xs) :
    t ∈ xs ↔ ∃ s ∈ states, Advances defs cfg started s t := by
  induction states generalizing xs with
  | nil => cases Option.some.inj hit; simp
  | cons s rest ih =>
    obtain ⟨first,one,more⟩ := Option.bind_eq_some.mp hit
    obtain ⟨tail,others,out⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj out
    have moves := (Node.inspected.mp one).2.1
    simp [(expansion moves).2,ih others]

theorem checked (ok : (Node.ofState defs started s).inspect cfg goal = some xs)
    (next : ∀ t ∈ xs, Resolves defs cfg started goal k t) :
    Resolves defs cfg started goal (s.1.width+k) s := by
  obtain ⟨safe,found,last⟩ := Node.inspected.mp ok
  cases xs with
  | nil => exact .settled safe (quiet found) (last rfl)
  | cons t ts =>
    obtain ⟨valid,which⟩ := expansion found
    exact .work safe valid ⟨t,(which _).mp (by simp)⟩ (fun y h => next y ((which y).mpr h))

theorem layer_ok {states : List State} (ok : layer cfg goal (states.map (Node.ofState defs started)) = some xs)
    (next : ∀ t ∈ xs, Resolves defs cfg started goal k t) :
    ∀ s ∈ states, Resolves defs cfg started goal (s.1.width+k) s := by
  induction states generalizing xs with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨head,found,more⟩ := Option.bind_eq_some.mp ok
    obtain ⟨tail,other,eq⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj eq
    intro t mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact checked found fun y h => next y (List.mem_append_left _ h)
    · exact ih other (fun y h => next y (List.mem_append_right _ h)) t later

theorem search_ok (ok : search defs cfg started goal fuel states = some k) :
    ∀ s ∈ states, Resolves defs cfg started goal k s := by
  induction fuel generalizing states k with
  | zero => cases states <;> simp [search] at *
  | succ fuel ih =>
    cases states with
    | nil => simp
    | cons a rest =>
      simp only [search] at ok
      obtain ⟨xs,found,more⟩ := Option.bind_eq_some.mp ok
      obtain ⟨cost,after,eq⟩ := Option.bind_eq_some.mp more
      cases Option.some.inj eq
      intro s h
      have layer := layer_ok found (fun t h => ih after t (mem_unique.mpr h)) s h
      exact layer.mono (Nat.add_le_add_right (width_le h) _)

/-- Each state inherits any sufficient selector budget from an earlier
    state. Productive layers preserve this relation for every goal. -/
def Frontier.From (defs : Definitions) (cfg : RunOptions) (started : Starts) (before current : List State) :=
  ∀ t ∈ current, ∃ s ∈ before, ∀ goal k,
    Resolves defs cfg started goal k s → Resolves defs cfg started goal k t

theorem Frontier.From.refl (states) : Frontier.From defs cfg started states states :=
  fun t here => ⟨t,here,fun _ _ ok => ok⟩

theorem Frontier.From.next (before_ : Frontier.From defs cfg started before states)
    (hit : layer cfg goal (states.map (Node.ofState defs started)) = some xs) :
    Frontier.From defs cfg started before (unique xs) := by
  intro t here
  obtain ⟨s,prior,step⟩ := (layer_moves hit).mp (mem_unique.mp here)
  obtain ⟨a,root,ok⟩ := before_ s prior
  exact ⟨a,root,fun _ _ ran => (ok _ _ ran).after step⟩

private theorem decrease (ok : Resolves defs cfg started goal k s) (move : Advances defs cfg started s t) :
    ∃ n < k, Resolves defs cfg started goal n t := by
  cases ok with
  | settled _ q _ => exact (q.never move).elim
  | work _ _ _ next => exact ⟨_,by have := s.1.width_pos; omega,next t move⟩

/-- If productive successors cover an earlier frontier, any common
    budget would imply a strictly smaller budget for the same states. -/
theorem persistent (earlier : Frontier.From defs cfg started before (s::rest))
    (hit : layer cfg goal ((s::rest).map (Node.ofState defs started)) = some xs)
    (same : before ⊆ xs) : search defs cfg started goal fuel (s::rest) = none := by
  let resolvesAt := fun k t => Resolves defs cfg started goal k t
  have less (k) (ok : ∀ t ∈ s::rest, resolvesAt k t) (t) (here : t ∈ s::rest) :
      ∃ n < k, resolvesAt n t := by
    obtain ⟨origin,mem,propagate⟩ := earlier t here
    obtain ⟨parent,from_,move⟩ := (layer_moves hit).mp (same mem)
    obtain ⟨n,lt,smaller⟩ := decrease (ok parent from_) move
    exact ⟨n,lt,propagate _ _ smaller⟩
  have impossible (k) : ¬∀ t ∈ s::rest, resolvesAt k t := by
    induction k with
    | zero => intro ok; obtain ⟨_,lt,_⟩ := less 0 ok s (.head _); omega
    | succ k ih =>
      intro ok
      apply ih
      intro t here
      obtain ⟨n,lt,smaller⟩ := less (k+1) ok t here
      exact Resolves.mono smaller (by omega)
  cases ran : search defs cfg started goal fuel (s::rest) with
  | none => rfl
  | some k => exact (impossible k (search_ok ran)).elim

/-- Return a sufficient stock budget and its all-order resolution proof. -/
def certify (defs : Definitions) (cfg : RunOptions) (started : Starts) (goal : Goal) (fuel : Nat) (s : State) :
    Option {n : Nat // Resolves defs cfg started goal n s} :=
  match ok : search defs cfg started goal fuel [s] with
  | none => none
  | some cost => some ⟨cost,search_ok ok s (by simp)⟩

end Vive.C.Service.Body.Scheduling
