-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement.Plan

/-! # Reachability before the first protocol interaction

    On an open FIFO with I/O enabled, a blocking receiver
    cannot advance before a peer interacts. After the first
    protocol interaction the ordinary network suffices. -/
namespace Vive.Core.Reference.Interleaving.Agreement

namespace Opening
open Waiting.Network (Signals State Reader targets moves bodies)

abbrev Checkpoint := Bool × Waiting.Network.State

def clear (g : Authority.Store) := g.1.2.ends.tx && g.1.2.pending.isEmpty

def initial (q : CheckedProc) : Checkpoint :=
  (clear (Runnable.grants q).shared, Waiting.Network.initial q)

def first : Option Instr → Option Bool
  | some (.step (.protocol (.recvWord true _)) ..) => none
  | some (.step (.protocol _) ..) => some false
  | _ => some true

def advance (p : Checked) (s : Signals) : Waiting.Network.Cursor → List Checkpoint
  | c@(.run name pc ..) => (bodies p name).flatMap fun q =>
    (first q.code[pc]?).toList.flatMap fun b => (moves p s c).map (b,·)
  | .join name pc ks cut l r =>
    (Waiting.Network.settle name pc ks cut l r).toList.map (fun x => (true,x,s)) ++
      (advance p s l).map (fun (b,x,z) => (b,.join name pc ks cut x r,z)) ++
      (advance p s r).map (fun (b,x,z) => (b,.join name pc ks cut l x,z))
  | _ => []

def edges (p : Checked) (c : Checkpoint) :=
  if c.1 then advance p c.2.2 c.2.1 else (moves p c.2.2 c.2.1).map (false,·)

def successors (p : Checked) (c : Checkpoint) : Result (List Checkpoint) :=
  if compatible p c.2 then return edges p c
  else throw "unresolved concurrent instructions with channel I/O enabled"

structure CheckedSet (p : Checked) (q : CheckedProc) where
  states : List Checkpoint
  start : initial q ∈ states
  matches_ : ∀ c ∈ states, compatible p c.2
  closed : ∀ c ∈ states, ∀ u ∈ edges p c, u ∈ states

def verify {p : Checked} (_ : Waiting.Network.Covered p q) : Result (CheckedSet p q) :=
  match h : Analysis.Reachable.reachableFromRoots [initial q] (successors p) with
  | .error why => .error why
  | .ok states =>
    have exact_ := Analysis.Reachable.reachableFromRoots_exact h
    have head := (exact_.2.1 _).mpr (Analysis.Reachable.Reach.root List.mem_cons_self)
    have check : ∀ s ∈ states, compatible p s.2 ∧ ∀ u ∈ edges p s, u ∈ states := by
      intro s here
      obtain ⟨_,done_,next⟩ := exact_.2.2 s here
      unfold successors at done_
      split at done_
      · cases done_
        exact ⟨by assumption,next⟩
      · contradiction
    .ok ⟨states,head,fun s h => (check s h).1,fun s h => (check s h).2⟩

end Opening

end Vive.Core.Reference.Interleaving.Agreement
