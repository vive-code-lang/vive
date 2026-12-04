-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Bound
import ViveProofs.Scheduling.Admission.Horizon

namespace ViveProofs.Scheduling.Admission.Dynamic.Deadline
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
open Dynamic.History (pack marker)
variable {e : Session σ}


def Maximum (e : Session σ) (cases_ : List (List Bool)) (n : Nat) :=
  (∃ pre ∈ cases_, Span e pre n) ∧ ∀ pre ∈ cases_, ∃ k ≤ n, Span e pre k

def Covers (cases_ : List (List Bool)) := ∀ b : Bits, ∃ pre ∈ cases_, ∃ t, b = pack pre t

structure Inventory (e : Session σ) (cases_ : List (List Bool)) : Prop where
  all : ∀ pre ∈ cases_, ∃ k, Span e pre k
  covers : Covers cases_

theorem Inventory.exists_ (known : Inventory e cases_) : ∃ n, Maximum e cases_ n := by
  obtain ⟨_,member,_⟩ := known.covers marker
  exact maximum cases_ (List.ne_nil_of_mem member) known.all

theorem sharp (ok : e.Stable) (covered : Covers cases_) (max_ : Maximum e cases_ n) : Budget e n where
  sufficient ts size := enough ok.toModel (fun b => by
    obtain ⟨values,hit,tail,rfl⟩ := covered b
    obtain ⟨_,lt,span⟩ := max_.2 _ hit
    exact span.works ok tail (Nat.le_trans lt size))
  necessary ts fresh all := by
    obtain ⟨_,_,span⟩ := max_.1
    exact span.lower (required ok.toModel fresh all _)

def measure (e : Session σ) (cases_ : List (List Bool)) (ticks : List Nat) :=
  latest (cases_.map fun pre => clock e (pack pre marker) ticks)

theorem measure_iff (ok : e.Stable) (ready : Inventory e cases_) :
    measure e cases_ ticks = some k ↔ Budget e k ∧ k ≤ ticks.length := by
  have use_ : measure e cases_ ticks = some k ↔ Maximum e cases_ k ∧ k ≤ ticks.length :=
    limit_iff (time := Span e) fun pre mem _ => span_iff ok.toModel (ready.all pre mem)
  rw [use_]
  constructor
  · rintro ⟨max_,size⟩; exact ⟨sharp ok ready.covers max_,size⟩
  · rintro ⟨bound,len⟩
    obtain ⟨_,max_⟩ := ready.exists_
    exact ⟨(Threshold.unique (sharp ok ready.covers max_) bound) ▸ max_,len⟩

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
