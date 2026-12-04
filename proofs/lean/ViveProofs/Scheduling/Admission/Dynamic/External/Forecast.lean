-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Retained
import ViveProofs.Scheduling.Admission.Dynamic.External.Behavior

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}

structure Comparison (p : Checked) (names : List String) (project_ : τ → σ) (reason : τ → Option String)
    (tested : Hosted.Driver τ) (actual : Hosted.Driver σ) (trial : Poller τ) (real : Poller σ) : Prop where
  offered : Supplies p names tested trial
  service : Supplies p names actual real
  tracks : TracksError project_ reason trial real

theorem Comparison.test (c : Comparison p names project_ reason tested d trial real) :
    Test p tested d project_ reason := c.tracks.test c.offered.linked c.service.linked

def forecast (project_ : τ → σ) (reason : τ → Option String) (v : Option Packet) (z : Store τ) : Behavior σ :=
  (reason z.2.2).elim (.returned v (Store.project project_ z)) .failed

/-- A return has an exact common threshold at most n. A
    diagnostic can occur on different turns across orders,
    each within the same upper bound n. -/
def ResolvedBy (e : Session σ) (b : Bits) (xs : Actuals) (width n : Nat) : Behavior σ → Prop
  | .returned v z => ∃ k ≤ n, ∃ slots, Exact e b k (.returned v.isSome slots) z ∧ emitted xs.length width v slots ∧ returned xs slots
  | .failed msg => Urgent e b n msg
  | .ongoing => False

theorem ResolvedBy.later {x : Behavior σ} (h : ResolvedBy e b xs w n x) (lt : n ≤ k) : ResolvedBy e b xs w k x := by
  cases x with
  | returned _ _ => obtain ⟨j,le,ans⟩ := h; exact ⟨j,Nat.le_trans le lt,ans⟩
  | failed _ => exact fun ts le => h ts (Nat.le_trans lt le)
  | ongoing => exact h

namespace Workers
variable (c : Workers src p name target nominal) (ok : c.valid xs)
  (law : Comparison p c.names project_ reason tested d trial real)
  (sync : c.Compatible xs trial) {x z : Store τ}
include c ok law

/-- The trial's completion forecasts the actual lexical result
    and certifies its timing across all real worker schedules. -/
theorem forecast_time (fit : aligned c.proc xs) (clear : reason x.2.2 = none) {v : Option Packet}
    (time : Exact (c.session tested cfg pol xs x.1 x.2.2) x.2.1 n (.returned v.isSome slots) z)
    (fields : emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots) :
    let result_ := forecast project_ reason v z
    describes src pol real name xs (Store.project project_ x) result_ ∧
      ResolvedBy (c.session d cfg pol xs x.1 (project_ x.2.2)) x.2.1 xs (resultWidth c.proc) n result_ := by
  let sample := c.session tested cfg pol xs x.1 x.2.2
  have common : Test sample.graph sample.driver d project_ reason := law.test
  unfold forecast
  cases stop_ : reason z.2.2
  · have exact_ := common.retained time stop_
    have finish := exact_.ready (ticks := List.replicate n 0) (by simp)
    refine ⟨?_,n,Nat.le_refl _,slots,exact_,fields⟩
    exact (c.left_iff (cfg := cfg) ok law.service).mpr ⟨fit,n,slots,finish,fields⟩
  · have limit := common.urgent clear stop_ time
    obtain ⟨i,_,first_⟩ := AtError.first (i := 0) (n := n) (limit _ (by simp))
    exact ⟨(c.first_error (cfg := cfg) ok law.service fit).mpr ⟨i,first_⟩,limit⟩

include sync in
theorem predict (clear : reason x.2.2 = none) (run : (source src pol (settled trial)).produces name xs x v z) :
    ∃ n, describes src pol real name xs (Store.project project_ x) (forecast project_ reason v z) ∧
      ResolvedBy (c.session d cfg pol xs x.1 (project_ x.2.2)) x.2.1 xs (resultWidth c.proc) n (forecast project_ reason v z) := by
  obtain ⟨fit,n,_,time,fields⟩ := (c.exact_iff (cfg := cfg) ok law.offered sync).mp run
  exact ⟨n,c.forecast_time ok law fit clear time fields⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
