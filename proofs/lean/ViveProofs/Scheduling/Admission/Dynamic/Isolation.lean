-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Fill
import ViveProofs.Scheduling.Admission.Dynamic.Single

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
open Interference (Independent)

private theorem base (c : Interference.Certificate raw p key) (ok : c.input args m)
    (seen_ : (boot c d cfg policy args m h).Seen t s) :
    Independent (Interference.advance p cfg policy) s.1.memory (job t) := by
  obtain ⟨typed,valid⟩ := ok
  have known := visits c typed seen_
  have act := (Interference.known known).2
  cases profile : c.plan with
  | shared ok =>
    apply Interference.pairs
    exact fun l r _ => Interference.Commute.reads
      ((act _ (Interference.present l)).accepts ok) ((act _ (Interference.present r)).accepts ok)
  | independent _ jobs =>
    exact Interference.gates.independent jobs known (fun h => by cases h)
  | partitioned all jobs grants plan =>
    obtain ⟨⟨_,_,done⟩,width⟩ := Fill.copy c all typed seen_
    rw [profile] at valid
    obtain ⟨ans,_⟩ := Runnable.localProviders (driver := d) (names := c.scope.frame.names) c.closed
    have tree := (Hosted.separated (c := c.scope) typed grants plan valid ans done).2.2
    exact Interference.gates.independent jobs known fun _ => Interference.compatible width tree fun a v => Hosted.has_rights grants (act a v).1

structure Session.Stable (e : Session σ) : Prop extends e.Model where
  independent : ∀ {t s bits}, e.Seen t s → Independent (action e.graph e.cfg e.policy) (s.1.memory,bits) (job t)

theorem stable (c : Interference.Certificate raw p key) (ok : c.input args m) (voter : single p) :
    (boot c d cfg policy args m h).Stable :=
  ⟨monitor c ok.1,fun loc => independent voter (visits c ok.1 loc) (base c ok loc)⟩

end ViveProofs.Scheduling.Admission.Dynamic
