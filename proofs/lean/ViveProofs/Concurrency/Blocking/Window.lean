-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Execution
import Vive.Core.Reference.Interleaving.Waiting.Bound

/-! # The next full round of priorities

    This window contains a selection of each live subtree. At
    reachable effect-certified sites the separate built-in
    protocol machine has no blocking instruction. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Execution)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Routing (subtree)
open Fairness (period)

def window (t : Task) (start tick : Nat) := start ≤ tick ∧ tick < start + 2^Waiting.depth t

private theorem length_le (here : subtree xs t = some part) : xs.length ≤ Waiting.depth t := by
  induction xs generalizing t with
  | nil => exact Nat.zero_le _
  | cons b rest ih =>
    cases t <;> try contradiction
    rename_i a f cut l r
    cases b <;> simp only [List.length_cons,Waiting.depth]
    · have small := ih (t := l) here
      omega
    · have small := ih (t := r) here
      omega

theorem window_sweeps (safe : Routing.clean t) (start : Nat) : Sweeps (window t start) t := by
  intro id child here live
  let xs := path id
  let k := Fairness.round xs start
  obtain ⟨lo,hi⟩ := Fairness.scheduled_range xs start
  have less : period xs ≤ 2^Waiting.depth t := Nat.pow_le_pow_right (by decide) (length_le here)
  refine ⟨Fairness.scheduled xs k,⟨lo,?_⟩,Fairness.assigned safe here live k⟩
  exact Nat.lt_of_lt_of_le hi (Nat.add_le_add_left less start)

private theorem nonblocking {cert : Effects.Control.Certificate p name contracts} (model : Execution cert env s state)
    (map : Aligned who t state) (codes : Bodies p t) : Authority.selected cfg i t = none := by
  induction t generalizing who i with
  | returned => rfl
  | active a =>
    obtain ⟨ins,site,kind⟩ := classified model map.running codes
    simp only [Authority.selected,Authority.action,site]
    split <;> try rfl
    rename_i h
    cases Option.some.inj h
    cases kind; contradiction
  | joining a f cut l r il ir =>
    have left := il (i := i/2) (map.child true) codes.1
    have right := ir (i := i/2) (map.child false) codes.2.1
    induction l using Vive.Compiler.Correspondence.Scheduling.forms <;>
      induction r using Vive.Compiler.Correspondence.Scheduling.forms <;>
      rw [Authority.selected.eq_def] <;> first | rfl | exact left | exact right | simp only [left,right,ite_self]

theorem Matched.no_protocol_wait {cert : Effects.Control.Certificate p name contracts}
    (m : Matched cert env rel t host) (codes : Bodies p t) : Waiting.blocked cfg shared_ t i = false := by
  obtain ⟨_,_,model,map,_⟩ := m
  rw [Waiting.blocked,nonblocking model map codes]
  rfl

end ViveProofs.Concurrency.Blocking
