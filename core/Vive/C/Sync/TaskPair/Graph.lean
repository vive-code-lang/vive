-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Protocol
import Vive.C.Sync.Joined.Closure

/-! A phase paired with the two paused worker heads. A head records either the next interaction or a terminal result. The typed interpreter counts private instructions between pauses, while the C interpreter supplies the next paused head. Reachability is checked by closing the finite graph under both child selections. -/
namespace Vive.C.Sync.TaskPair

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)

abbrev Team := Joined.Network.Team
abbrev Node (H : Type) := Joined.Network.Node H Phase

def start (z : Bool) (actors : Team H) := Joined.Network.Node.mk (Phase.start z) actors

structure Reader (H : Type) where
  send : H → Recipe → Option (H × Nat)
  terminal : H → Bool
  live : ∀ {h r k}, send h r = some k → terminal h = false

namespace Reader
variable (r : Reader H)

def advance (n : Node H) (side : Side) := do
  let h := n.team.at side
  match n.phase.predict side with
  | none => if r.terminal h then some (n,0) else none
  | some (q,ph) =>
    let (k,duration) ← r.send h q
    return ({phase := ph,team := n.team.put side k : Node H},duration)

def edge (n : Node H) (s : Side) := (r.advance n s).map Prod.fst

def walk (n : Node H) (ss : List Side) := ss.foldlM r.edge n

def valid (last : Team H) (n : Node H) := n.phase.finished → n.team = last
instance [DecidableEq H] {last : Team H} : Decidable (valid last v) := by unfold valid; infer_instance

abbrev Closed (last : Team H) := Joined.Network.Closed (valid last) r.edge
abbrev Closure (last : Team H) := Joined.Network.Closure (valid last) r.edge

def close? [DecidableEq H] (last : Team H) (n : Node H) (bound : Nat) : Option (r.Closure last n) :=
  Joined.Network.certify (valid last) r.edge n bound

variable {r : Reader H} {n : Node H} {side : Side} {last : Team H} {nodes : List (Node H)}

theorem Closed.final_ (ok : r.Closed last nodes) (hit : n ∈ nodes) (end_ : n.phase.finished) : n.team = last := (ok _ hit).1 end_

theorem Closed.step (ok : r.Closed last nodes) (hit : n ∈ nodes) (side : Side) :
    ∃ v d, r.advance n side = some (v,d) ∧ v ∈ nodes := by
  obtain ⟨z,mem,at_⟩ := Joined.Network.Closed.next ok hit side
  obtain ⟨⟨w,d⟩,got,rfl⟩ := Option.map_eq_some'.mp at_
  exact ⟨_,_,got,mem⟩

theorem Closed.call (ok : r.Closed last nodes) (hit : n ∈ nodes)
    (prediction : n.phase.predict side = some (q,ph)) :
    ∃ next d, r.send (n.team.at side) q = some (next,d) ∧ Joined.Network.Node.mk ph (n.team.put side next) ∈ nodes := by
  obtain ⟨u,wait_,edge_,mem⟩ := ok.step hit side
  simp only [advance,prediction] at edge_
  obtain ⟨⟨k,d⟩,post_,e⟩ := Option.bind_eq_some.mp edge_
  cases e
  exact ⟨_,_,post_,mem⟩

theorem Closed.end_ (ok : r.Closed last nodes) (hit : n ∈ nodes) (side : Side) :
    r.terminal (n.team.at side) = (n.phase.predict side).isNone := by
  cases pre : n.phase.predict side with
  | none =>
    obtain ⟨u,_,go,_⟩ := ok.step hit side
    simp only [advance,pre] at go
    split at go <;> first | assumption | contradiction
  | some pair =>
    obtain ⟨q,ph⟩ := pair
    obtain ⟨_,_,sent,_⟩ := ok.call hit pre
    exact r.live sent

theorem Closed.returned (ok : r.Closed last nodes) (hit : n ∈ nodes) :
    (r.terminal n.team.left && r.terminal n.team.right) = n.phase.finished := by
  change (r.terminal (n.team.at .left) && r.terminal (n.team.at .right)) = _
  rw [ok.end_ hit,ok.end_ hit]
  cases n.phase <;> rfl

end Reader

end Vive.C.Sync.TaskPair
