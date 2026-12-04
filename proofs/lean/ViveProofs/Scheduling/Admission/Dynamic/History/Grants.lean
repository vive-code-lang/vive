-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Physical
import ViveProofs.Scheduling.Admission.Host

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Scheduling (driven turn)
open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp stamp at_leaf child)


/-- The scheduled policy determines whether the proposed grant
    creates children. Its exact activation and before/after worlds
    remain available in the chronological stamp. -/
def Effective (pol : RunPolicy) (q : OfferAt) :=
  ∃ a, q.mark.before = .active a ∧ request a.frame ∧ issued q.mark.after = (pol.admitParallel && q.bit)

private theorem used {vote : Nat → Activation → Bool} (step : Hosted.step d p cfg policy i x t (vote i) = .ok (u,y))
    (mem : v ∈ offer i (stamp [] i t u x.1 y.1) (vote i)) : Effective policy v := by
  let s := stamp [] i t u x.1 y.1
  change v ∈ offer i s _ at mem
  cases h : s.before <;> simp only [offer,actor,h] at mem
  case active a =>
    split at mem <;> try contradiction
    rename_i conditional
    cases List.mem_singleton.mp mem
    have move := at_leaf (world := Prod.fst) step h
    have no : Provider.Replay.request? p a.frame = none := by
      cases Provider.Replay.request? p a.frame
      · rfl
      rename_i req
      simp [request,req.site] at conditional
    rw [select_empty no] at move
    unfold Except.map at move
    split at move <;> try contradiction
    rename_i result_ go
    obtain ⟨gate_,no⟩ := Bool.and_eq_true_iff.mp conditional
    have actual := atGate (a := a) gate_ go
    have tag := congrArg Prod.fst (Except.ok.inj move)
    change result_.1 = s.after at tag
    have plain : mandatory a = false := by simpa [mandatory] using no
    refine ⟨a,h,conditional,?_⟩
    simp only [launch,plain,Bool.false_or] at actual
    exact tag ▸ actual
  all_goals contradiction

theorem granted (r : RecordedAt d p cfg policy vote t x ticks log u y) :
    ∀ q ∈ events vote ticks log, Effective policy q := by
  induction r with
  | nil => simp [events]
  | cons step _ ih =>
    simp only [events_cons,List.mem_append]
    exact fun _ mem => mem.elim (used step) (ih _)

end ViveProofs.Scheduling.Admission.Dynamic.History
