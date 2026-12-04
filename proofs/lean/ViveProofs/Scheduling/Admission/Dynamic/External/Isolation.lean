-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Quiet
import ViveProofs.Scheduling.Admission.Dynamic.External.Progress
import ViveProofs.Scheduling.Admission.Dynamic.Consistent

namespace ViveProofs.Scheduling.Admission.Dynamic.External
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
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)
variable {poll : Poller σ}

def separate (p : Checked) := Interference.inventory p (fun _ => Interference.readOnly) || Interference.gates p false

private theorem base (safe : separate p) (tree : Hosted.Visits src p names policy q args t) :
    Independent (Interference.advance p cfg policy) m (job t) := by
  rcases Bool.or_eq_true_iff.mp safe with all | part
  · have act := (Interference.known tree).2
    apply Interference.pairs
    exact fun l r _ => Interference.Commute.reads
      ((act _ (Interference.present l)).accepts all) ((act _ (Interference.present r)).accepts all)
  · exact Interference.gates.independent part tree (fun h => by cases h)

/-- Worker effects commute, the grant stream has one consumer
    at each fork, and raw requests belong to the parent. -/
def independent (p : Checked) := outside p && single p && separate p

theorem independent.outside (ok : independent p) : outside p :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem independent.siblings (law : independent p) (tree : Hosted.Visits src p names policy q args t) :
    Independent ((engine poll).action p cfg policy) (m,bits,h) (job t) := by
  obtain ⟨both,mem⟩ := Bool.and_eq_true_iff.mp law
  obtain ⟨outside_,one⟩ := Bool.and_eq_true_iff.mp both
  exact stable outside_ tree (Dynamic.independent one tree (base mem tree))

abbrev Consistent (e : Session σ) (poll : Poller σ) := e.Consistent Projection.hosted (act e poll)

theorem Workers.consistent (c : Workers src p name target nominal) (ok : aligned c.proc xs)
    (service : Supplies p c.names d poll) (all : independent p) :
    Consistent (c.session d cfg policy xs m h) poll where
  toTracks := c.coupled ok service
  clean := by rintro _ ⟨_,_,_,seen_,rfl⟩; exact (c.safe ok service.replies seen_).1
  independent := by
    rintro _ ⟨_,_,_,seen_,rfl⟩
    exact independent.siblings all (c.visits ok service.replies seen_)

end ViveProofs.Scheduling.Admission.Dynamic.External
