-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Intent
import ViveProofs.Scheduling.Admission.Dynamic.External.Endless
import ViveProofs.Expressions.Progress.Nondeterminism

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.SmallStep (Inputs Blocks Diverges)
open Lexical.SmallStep.Intent (seeks)
open Lexical.SmallStep.Requested (missing)
open Lexical (HostFrame resultWidth)
open Lexical.Borrowed (Actuals aligned callArgs)
open Physical (Pending Endless)

def unanswered (driver : Provider.Oracle σ) : Watch σ :=
  ⟨fun _ => False,fun n args w => ¬∃ out k, driver n args w.1 w.2.2 out k⟩

theorem missing_iff (driver : Provider.Oracle σ) :
    missing (offered key pol driver) = (unanswered driver).given key := by
  funext leaf args x
  apply propext
  by_cases yes : leaf = .external key
  · subst leaf
    rw [Watch.own]
    exact ⟨fun no => no ⟨_,_,own.mpr ⟨rfl,rfl⟩⟩,False.elim⟩
  · rw [Watch.other _ yes]
    constructor
    · rintro no ⟨out,h,given⟩
      exact no ⟨out,(x.2.1,h),(other yes).mpr ⟨given,rfl⟩⟩
    · rintro no ⟨out,y,given⟩
      exact no ⟨out,y.2,((other yes).mp given).1⟩

abbrev root (q : CheckedProc) (xs : Actuals) (s : Store σ) := Physical.launch q (callArgs xs (resultWidth q)) s.1 s.2

variable {driver : Provider.Oracle σ} (c : Sequential src p name target nominal true) (ok : c.valid xs)
  (fit : aligned c.proc xs) (h : HostFrame.conforms p driver) {x : Store σ}

theorem selected (c : Sequential src p name target nominal enabled) : Machine.findProc p target = .ok c.proc := by
  rw [Machine.findProc,c.selected]

include c ok fit h

/-- A lexical launch or provider request with given operands,
    memory and supplier state is reachable exactly when the
    original selected worker can issue that request. -/
theorem pending_iff (watch : Watch σ) :
    seeks (source src pol driver) watch.intent name xs x ↔ Pending p pol driver watch (root c.proc xs x) := by
  have probed := Lexical.SmallStep.Requested.prefix_iff (policy := pol) (mem := x.1) (h := x.2)
    (watch := watch.given (Virtual.symbol p)) c.lexical (inputs c ok fit) (available (pol := pol) h)
  rw [c.worker] at probed
  exact (intent c ok fit h watch x).trans (probed.trans (Physical.pending (selected c)))

/-- The only blocked lexical commands arise from an actual
    prepared native request with no permitted reply. -/
theorem blocked_iff : Blocks (source src pol driver) name xs x ↔
    Pending p pol driver (unanswered driver) (root c.proc xs x) := by
  have signal_ := Lexical.SmallStep.Requested.blocks_iff (policy := pol) (mem := x.1) (h := x.2)
    c.lexical (inputs c ok fit) (available (pol := pol) h)
  rw [c.worker,missing_iff] at signal_
  exact (Agreement.stalled (coupled c ok fit h)).symm.trans (signal_.trans (Physical.pending (selected c)))

/-- A single infinite execution exists on the original selected
    graph iff some lexical execution diverges under the same
    partial relation and the same sequence of launch proposals. -/
theorem infinite_iff : Diverges (source src pol driver) name xs x ↔ Endless p pol driver (root c.proc xs x) := by
  have live := ViveProofs.Expressions.Progress.may_iff (policy := pol) (mem := x.1) (state := x.2)
    c.lexical (inputs c ok fit) (available (pol := pol) h)
  rw [c.worker] at live
  have known : Physical.Kept p (root c.proc xs x) := ViveProofs.Concurrency.Serial.Known.entry (selected c)
  exact (Agreement.infinite (coupled c ok fit h)).symm.trans (live.trans (Physical.continuous known).symm)


end ViveProofs.Scheduling.Admission.Dynamic.External
