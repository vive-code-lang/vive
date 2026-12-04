-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Pair
import Vive.C.Sync.Joined.Schedule

/-! A finite graph of paired symbolic C endpoints. The candidate search explores both actor selections, including repeated polls, and the certificate checks closure independently. Each node identifies the current handshake phase. Both actual C returns occur exactly in the final phase and restore the original token and counter arguments. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program)
open Joined (Phase Config Side)

def completion : TestPair :=
  let args := [Callback.Workers.Cell.word first,.word second]
  ⟨.ret ⟨.success,args⟩,.ret ⟨.failure,args⟩⟩

structure Node where
  phase : Phase
  team : TestPair
  deriving DecidableEq, Repr

def edge (p : Program) (c : Config) (seed : UInt64) (v : Node) (side : Side) : Option Node :=
  match Recipe.forecast c seed v.phase side with
  | none => if endpoint (v.team.at side) then some v else none
  | some (recipe,target) => (post p (v.team.at side) recipe).map fun after_ => ⟨target,v.team.put side after_⟩

private def gather (p : Program) (c : Config) (seed : UInt64) (acc : List Node) : Nat → List Node → Option (List Node)
  | _,[] => some acc
  | 0,_ => none
  | n+1,a::rest => do
    if acc.contains a then gather p c seed acc n rest else
      let l ← edge p c seed a .left
      let r ← edge p c seed a .right
      gather p c seed (a :: acc) n (l :: r :: rest)

def Enclosed (nodes : List Node) (t : Option Node) := ∃ v ∈ nodes, t = some v
instance : Decidable (Enclosed n t) := by unfold Enclosed; infer_instance

def Finished (n : Node) := if n.phase = .done then n.team = completion else n.team.stopped = false
instance : Decidable (Finished v) := by unfold Finished; infer_instance

def Closed (p : Program) (c : Config) (seed : UInt64) (nodes : List Node) :=
  ∀ n ∈ nodes, Finished n ∧ Enclosed nodes (edge p c seed n .left) ∧ Enclosed nodes (edge p c seed n .right)
instance : Decidable (Closed p c seed nodes) := by unfold Closed; infer_instance

structure Closure (p : Program) (c : Config) (seed : UInt64) (initial : TestPair) where
  nodes : List Node
  first_ : ⟨.entry,initial⟩ ∈ nodes
  transitions : Closed p c seed nodes

def closure? (p : Program) (c : Config) (seed : UInt64) (initial : TestPair) : Option (Closure p c seed initial) := do
  let node := Node.mk .entry initial
  let nodes ← gather p c seed [] (cost p) [node]
  if ok : node ∈ nodes ∧ Closed p c seed nodes then return ⟨nodes,ok.1,ok.2⟩
  none

theorem Closed.next (s : Closed p c seed nodes) (mem : n ∈ nodes) (side : Side) : Enclosed nodes (edge p c seed n side) := by
  cases side
  · exact (s n mem).2.1
  · exact (s n mem).2.2

theorem no_alloc (r : Recipe.forecast c seed stage side = some (recipe,last)) :
    (recipe.note x).call.allocation none := by
  cases stage <;> cases side <;> cases r <;> trivial

end Vive.C.Sync.Native
