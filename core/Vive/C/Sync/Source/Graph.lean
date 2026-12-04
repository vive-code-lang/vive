-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Demand
import Vive.C.Sync.Joined.Closure

/-! A node records each actor at the end of its next finite segment of ordinary instructions. The current phase selects a primitive recipe. Its returned value determines the next segment, including returns through saved calls. Retried comparisons and clear reads can revisit a previous node. -/
namespace Vive.C.Sync.Source

open Core.Reference.Interleaving
open Native (Recipe)
open Joined (Side Phase Config)
variable {p : Core.Checked}

structure Team (p : Core.Checked) where
  left : Head p
  right : Head p
  deriving DecidableEq

def Team.at (t : Team p) (side : Side) := match side with | .left => t.left | .right => t.right
def Team.put (t : Team p) (side : Side) (h : Head p) :=
  match side with | .left => {t with left := h} | .right => {t with right := h}

structure Node (p : Core.Checked) where
  phase : Phase
  team : Team p
  deriving DecidableEq

abbrev advance (h : Head p) (r : Recipe) := Segments.post (reader p) h (demand r)
def side_step (cfg : Config) (seed : UInt64) (n : Node p) (s : Side) : Option (Node p × Nat) := do
  let top := n.team.at s
  match Recipe.forecast cfg seed n.phase s with
  | none => if top.stopped then some (n,0) else none
  | some (r,phase) =>
    let sent ← advance top r
    return (⟨phase,n.team.put s sent.next.head⟩,sent.next.length)

def edge (cfg : Config) (seed : UInt64) (n : Node p) (s : Side) := (side_step cfg seed n s).map Prod.fst

def forOrder (cfg : Config) (seed : UInt64) (n : Node p) (order : List Side) :=
  order.foldlM (edge cfg seed) n

structure Last where
  left : Frame
  right : Frame
  deriving DecidableEq

def Last.team (p : Core.Checked) (t : Last) : Team p := ⟨.returned true t.left,.returned false t.right⟩

def finished (t : Last) (n : Node p) :=
  if n.phase = .done then n.team = t.team p else (n.team.left.stopped && n.team.right.stopped) = false
instance {z : Node p} : Decidable (finished t z) := by unfold finished; infer_instance

abbrev Closure (cfg : Config) (seed : UInt64) (team : Team p) (last : Last) :=
  Joined.Network.Closure (finished last) (edge cfg seed) ⟨.entry,team⟩

def ending (cfg : Config) (seed : UInt64) (team : Team p) : Option Last := do
  let ⟨.done,.returned true xs,.returned false ys⟩ ← forOrder cfg seed ⟨.entry,team⟩ Joined.sides | none
  return ⟨xs,ys⟩

end Vive.C.Sync.Source
