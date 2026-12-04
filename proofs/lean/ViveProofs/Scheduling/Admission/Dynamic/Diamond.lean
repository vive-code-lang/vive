-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Consistent
import ViveProofs.Scheduling.Admission.Dynamic.Isolation
import ViveProofs.Scheduling.Admission.Dynamic.Paths

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (Chain Independent Diamond Normal)

namespace Session

def Reached (e : Session σ) (x : Data) := ∃ t s bits, e.Seen t s ∧ data t s bits = x
def edge (e : Session σ) (x y : Data) := e.Reached x ∧ ∃ i, e.advance i x y

variable {e : Session σ}

theorem Model.extend (ok : e.Model) (seen_ : e.Reached x) (move_ : e.advance i x y) : e.Reached y :=
  ok.tracks.extend seen_ move_

theorem Model.clean (ok : e.Model) (seen_ : e.Reached x) : Clean x.1 := by
  obtain ⟨_,_,_,before,rfl⟩ := seen_
  exact (ok.safe before).1

theorem Stable.rule (ok : e.Stable) (seen_ : e.Reached x) : Independent (action e.graph e.cfg e.policy) x.2 x.1 := by
  obtain ⟨_,_,_,before,rfl⟩ := seen_
  exact ok.independent before

theorem Stable.consistent (ok : e.Stable) : e.Consistent Projection.closed (action e.graph e.cfg e.policy) where
  toTracks := ok.toModel.tracks
  clean := ok.toModel.clean
  independent := ok.rule

theorem Stable.diamond (ok : e.Stable) : Diamond e.edge := ok.consistent.diamond

theorem Model.history (ok : e.Model) (path_ : e.path bits ticks u z rest) :
    ∃ n ≤ ticks.length, (phase u = .live → n = ticks.length) ∧
      Chain e.edge (e.origin bits) n (data u z rest) ∧ z.2 = e.host :=
  ok.tracks.history path_

theorem final : Normal e.edge (Serial.final out x) := completed (v := Projection.closed)

end Session

end ViveProofs.Scheduling.Admission.Dynamic
