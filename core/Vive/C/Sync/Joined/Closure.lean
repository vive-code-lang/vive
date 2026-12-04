-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Schedule

/-! A finite certificate for a graph with two actor choices. Candidate enumeration is separate from the final closure proof, which checks both outgoing edges and the endpoint predicate at each reached vertex. -/
namespace Vive.C.Sync.Joined

namespace Network

structure Team (H : Type) where
  left : H
  right : H
  deriving DecidableEq, Repr

def Team.at (t : Team H) : Side → H | .left => t.left | .right => t.right

def Team.put (t : Team H) (s : Side) (h : H) :=
  match s with | .left => {t with left := h} | .right => {t with right := h}

structure Node (H Stage : Type) where
  phase : Stage
  team : Team H
  deriving DecidableEq, Repr

abbrev Edge (α : Type) := α → Side → Option α
variable {α : Type} {edge : Edge α}

private def gather [DecidableEq α] (e : Edge α) (acc : List α) : Nat → List α → Option (List α)
  | _,[] => some acc
  | 0,_ => none
  | n+1,a::rest => do
    if a ∈ acc then gather e acc n rest else
      let l ← e a .left
      let r ← e a .right
      gather e (a :: acc) n (l :: r :: rest)

def Enclosed (nodes : List α) (t : Option α) := ∃ v ∈ nodes, t = some v
instance [DecidableEq α] {nodes : List α} : Decidable (Enclosed nodes t) := by unfold Enclosed; infer_instance

def Closed (valid : α → Prop) (e : Edge α) (nodes : List α) :=
  ∀ n ∈ nodes, valid n ∧ Enclosed nodes (e n .left) ∧ Enclosed nodes (e n .right)
instance [DecidableEq α] {valid : α → Prop} [DecidablePred valid] : Decidable (Closed valid e nodes) := by
  unfold Closed; infer_instance

theorem Closed.next (s : Closed valid edge nodes) (mem : n ∈ nodes) (side : Side) : Enclosed nodes (edge n side) := by
  cases side
  · exact (s n mem).2.1
  · exact (s n mem).2.2

structure Closure (valid : α → Prop) (e : Edge α) (start : α) where
  nodes : List α
  first_ : start ∈ nodes
  transitions : Closed valid e nodes

def certify [DecidableEq α] (valid : α → Prop) [DecidablePred valid] (e : Edge α) (start : α) (fuel : Nat) :
    Option (Closure valid e start) := do
  let ns ← gather e [] fuel [start]
  if ok : start ∈ ns ∧ Closed valid e ns then return ⟨ns,ok.1,ok.2⟩
  none
end Network

end Vive.C.Sync.Joined
