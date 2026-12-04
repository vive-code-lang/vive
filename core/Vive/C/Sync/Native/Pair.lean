-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Sequence

/-! At a pthread launch both private workers run to their next interaction. Each visit executes one external call of the chosen worker and advances its private stack. Selecting a worker that has returned leaves the pair intact. The parent can resume only after both child returns. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program Return Term concrete)
open Joined (Side)
open Atomic (Heap)

structure Pair (W V : Type) where
  left : Head W V
  right : Head W V
  deriving DecidableEq, Repr

abbrev TestPair := Pair Term Nat
abbrev LivePair := Pair UInt64 Descriptor

def Pair.at (v : Pair W V) (s : Side) := match s with | .left => v.left | .right => v.right
def Pair.put (v : Pair W V) (s : Side) (h : Head W V) :=
  match s with | .left => {v with left := h} | .right => {v with right := h}

def Pair.map (x : Keys) (p : TestPair) : LivePair := ⟨Bind.head x.env.map p.left,Bind.head x.env.map p.right⟩

@[simp] theorem Pair.mapped (v : TestPair) : (v.map x).at s = Bind.head x.env.map (v.at s) := by cases s <;> rfl
theorem Pair.next (v : TestPair) : (v.map x).put s (Bind.head x.env.map h) = (v.put s h).map x := by cases s <;> rfl

def endpoint : Head W V → Bool | .ret _ => true | _ => false
def Pair.stopped (s : Pair W V) := endpoint s.left && endpoint s.right

@[simp] theorem endpoint_eq : endpoint (Bind.head f h) = endpoint h := by cases h <;> rfl
@[simp] theorem Pair.stopped_eq (p : TestPair) : (p.map x).stopped = p.stopped := by simp [map,stopped]

def startPair (p : Program) (alg : Callback.Workers.Algebra W V) (fuel : Nat) (b : Branch W V) : Option (Pair W V) := do
  return ⟨←seek p alg fuel b.left,←seek p alg fuel b.right⟩

def visit (p : Program) (n : Nat) (text : String) (team : LivePair) (h : Heap) (side : Side) : Option (Run LivePair) :=
  if endpoint (team.at side) then some ⟨team,[],h⟩
  else (send p n text (team.at side) none h).map fun v => ⟨team.put side v.next_,[v.note],v.heap⟩

def schedule (p : Program) (n : Nat) (text : String) (team : LivePair) (h : Heap) : List Side → Option (Run LivePair)
  | [] => some ⟨team,[],h⟩
  | s::ss => do
    let step_ ← visit p n text team h s
    let rest ← schedule p n text step_.state step_.heap ss
    return rest.prepend step_.history

def rejoin (fork_ : Branch W V) (r : Pair W V) : Option (Cursor W V) := do
  let .ret l := r.left | none
  let .ret h := r.right | none
  fork_.join l h

theorem entered {p : Program} {b : Branch Term Nat} (h : startPair p symbols (cost p) b = some team)
    (x : Keys) (ok : Holds p n) : startPair p concrete n (Bind.branch x.env.map b) = some (team.map x) := by
  obtain ⟨l,left_,r⟩ := Option.bind_eq_some.mp h
  obtain ⟨q,right_,done_⟩ := Option.bind_eq_some.mp r
  cases done_
  simp [startPair,Bind.branch,Bind.seek (preserves x.env) left_ ok,Bind.seek (preserves x.env) right_ ok,Pair.map]

theorem rejoined {b : Branch Term Nat} {team : TestPair} (h : rejoin b team = some c) (x : Keys) :
    rejoin (Bind.branch x.env.map b) (team.map x) = some (Bind.cursor x.env.map c) := by
  rcases team with ⟨l,r⟩
  cases l <;> cases r <;> try contradiction
  exact (Bind.join x.env.map).trans (congrArg (Option.map (Bind.cursor x.env.map)) h)

theorem unfinished {v : Pair W V} (s : ¬ v.stopped) : rejoin g v = none := by
  rcases v with ⟨l,r⟩
  cases l <;> cases r <;> first | rfl | exact (s rfl).elim

end Vive.C.Sync.Native
