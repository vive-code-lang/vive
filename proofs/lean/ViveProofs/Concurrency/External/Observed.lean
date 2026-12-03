-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Replay

/-! A driver restricted to the requests at the actual prefixes
    of one schedule. It retains exactly the reached waiting
    and completed replies and replays the original schedule. -/
namespace ViveProofs.Concurrency.External

open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)
variable {σ : Type} {driver : Driver σ} {rule : Rule σ} {r : Request} {e : Session σ} {s : State σ}

def Reached (e : Session σ) (d : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) (r : Request) (host : σ) :=
  ∃ xs i ys u z, ticks = xs++i::ys ∧ e.run d t s xs = .ok (u,(z,host)) ∧ e.inspect i u z = .ok (u,z,some r)

def admits (e : Session σ) (d : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) : Rule σ :=
  fun r host _ _ => Reached e d t s ticks r host

theorem reaches (e : Session σ) (d : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) :
    Allows e d (admits e d t s ticks) t s ticks := fun eq ran visible _ _ _ => ⟨_,_,_,_,_,eq,ran,visible⟩

noncomputable def observed (e : Session σ) (d : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) :=
  restricted (admits e d t s ticks) d

theorem reply_iff :
    observed e driver t s ticks decl args m host = .ok (ans,next) ↔
      driver decl args m host = .ok (ans,next) ∧ Reached e driver t s ticks ⟨decl,args,m⟩ host :=
  restricted_ok (r := ⟨decl,args,m⟩)

theorem observed_run (run : e.run driver t s ticks = .ok (u,z)) :
    e.run (observed e driver t s ticks) t s ticks = .ok (u,z) := Allows.replay (reaches e driver t s ticks) run

theorem observed_allows (valid : Allows e driver rule t s ticks)
    (reply : observed e driver t s ticks decl args m host = .ok (ans,next)) :
    rule ⟨decl,args,m⟩ host ans next := by
  obtain ⟨sent,_,_,_,_,_,eq,ran,visible⟩ := reply_iff.mp reply
  exact valid eq ran visible _ _ sent

end ViveProofs.Concurrency.External
