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

private theorem Node.relax {before after : Goal} (h : after.Relaxes before)
    (ok : Node.inspect cfg before node = some xs) : Node.inspect cfg after node = some xs := by
  unfold Node.inspect at ok ⊢
  split at ok <;> try contradiction
  rename_i safe
  simp only [h.1 _ safe,if_true]
  obtain ⟨children,found,passed⟩ := Option.bind_eq_some.mp ok
  rw [found]
  cases children with
  | cons t rest => simpa using passed
  | nil =>
    have good : before.finish node.state := by
      cases hit : before.finish node.state <;> simp_all
    simpa [good,h.2 _ good] using passed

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

theorem checked (ok : (Node.ofState defs started s).inspect cfg goal = some xs)
    (next : ∀ t ∈ xs, Resolves defs cfg started goal k t) :
    Resolves defs cfg started goal (s.1.width+k) s := by
  unfold Node.inspect at ok
  split at ok <;> try contradiction
  rename_i safe
  obtain ⟨children,found,guarded⟩ := Option.bind_eq_some.mp ok
  split at guarded <;> try contradiction
  rename_i ok
  cases Option.some.inj guarded
  cases xs with
  | nil => exact .settled safe (quiet found) (by simpa using ok)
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
