-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Pair
import Vive.C.Sync.Joined.Closure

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

def Finished (n : Node) := if n.phase = .done then n.team = completion else n.team.stopped = false
instance : Decidable (Finished v) := by unfold Finished; infer_instance

abbrev Enclosed := Joined.Network.Enclosed (α := Node)
abbrev Closed (p : Program) (c : Config) (seed : UInt64) := Joined.Network.Closed Finished (edge p c seed)
abbrev Closure (p : Program) (c : Config) (seed : UInt64) (initial : TestPair) :=
  Joined.Network.Closure Finished (edge p c seed) ⟨.entry,initial⟩

def closure? (p : Program) (c : Config) (seed : UInt64) (initial : TestPair) : Option (Closure p c seed initial) :=
  Joined.Network.certify Finished (edge p c seed) ⟨.entry,initial⟩ (cost p)

theorem Closed.next (s : Closed p c seed nodes) (mem : n ∈ nodes) (side : Side) : Enclosed nodes (edge p c seed n side) :=
  Joined.Network.Closed.next s mem side

theorem no_alloc (r : Recipe.forecast c seed stage side = some (recipe,last)) :
    (recipe.note x).call.allocation none := by
  cases stage <;> cases side <;> cases r <;> trivial

end Vive.C.Sync.Native
