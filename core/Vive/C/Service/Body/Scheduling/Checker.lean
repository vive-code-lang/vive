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

def Node.inspect (node : Node) : Option (List State) :=
  if goal.always node.state then do
    let xs ← node.expand cfg
    if xs.isEmpty && !goal.finish node.state then none else some xs
  else none

def layer : List Node → Option (List State)
  | [] => some []
  | node::rest => do
    let moves ← node.inspect cfg goal
    let more ← layer rest
    return moves ++ more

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
  unfold Node.inspect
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
    simp only [Scheduling.layer,Node.relax h passed,ih rest_]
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

/-- If productive successors contain the whole incoming frontier, no
    later frontier can become empty, whatever the order of its states. -/
theorem persistent (hit : layer cfg goal ((s::rest).map (Node.ofState defs started)) = some xs)
    (same : s::rest ⊆ xs) : search defs cfg started goal fuel (s::rest) = none := by
  suffices ∀ current, s::rest ⊆ current → search defs cfg started goal fuel current = none from
    this _ (fun _ h => h)
  induction fuel with
  | zero =>
    intro current contains
    have mem := contains (List.mem_cons_self (a := s))
    cases current <;> first | contradiction | rfl
  | succ fuel ih =>
    intro current contains
    have mem := contains (List.mem_cons_self (a := s))
    cases current with
    | nil => contradiction
    | cons head tail =>
      simp only [search]
      cases expanded : layer cfg goal ((head::tail).map (Node.ofState defs started)) with
      | none => rfl
      | some children =>
        have retained : s::rest ⊆ unique children := by
          intro t prior
          obtain ⟨u,known,move⟩ := (layer_moves hit).mp (same prior)
          exact mem_unique.mpr ((layer_moves expanded).mpr ⟨u,contains known,move⟩)
        simp only [bind,Option.bind,ih _ retained]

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

/-- Return a sufficient stock budget and its all-order resolution proof. -/
def certify (defs : Definitions) (cfg : RunOptions) (started : Starts) (goal : Goal) (fuel : Nat) (s : State) :
    Option {n : Nat // Resolves defs cfg started goal n s} :=
  match ok : search defs cfg started goal fuel [s] with
  | none => none
  | some cost => some ⟨cost,search_ok ok s (by simp)⟩

end Vive.C.Service.Body.Scheduling
