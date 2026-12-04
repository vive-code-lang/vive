-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Balanced
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Serial
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Maximum

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}

open Deadline (Returns Budget)
open History (pack marker)

abbrev Times (e : Session σ) (cases_ : List (List Bool)) := Deadline.Inventory e cases_ (Deadline.Serial e)
abbrev Limit (e : Session σ) (cases_ : List (List Bool)) (n : Nat) := Deadline.Maximum e cases_ n (Deadline.Serial e)

theorem total (known : Times e cases_) : LeftTotal e := by
  intro b
  obtain ⟨pre,mem,r,rfl⟩ := known.covers b
  obtain ⟨k,h⟩ := known.all pre mem
  exact ⟨k,(h.returns r).mpr (Nat.le_refl k)⟩

theorem stops (ready : e.ready e.start e.initial) : (∀ b, Returns e b ts) ↔ ¬Live e ts := by
  constructor
  · rintro all ⟨b,t,s,r,run,on⟩
    obtain ⟨_,_,_,end_,stop_⟩ := all b
    rw [(Prod.mk.inj (run.unique end_)).1] at on
    exact stop_ on
  · intro no b
    obtain ⟨_,_,_,path_⟩ := ready.script ts b
    exact ⟨_,_,_,path_,fun on => no ⟨b,_,_,_,path_,on⟩⟩

theorem Balanced.enough (moves : Balanced e) (same : ts.length = ys.length) (all : ∀ b, Returns e b ts) :
    ∀ b, Returns e b ys :=
  (stops moves.ready).mpr (fun h => (stops moves.ready).mp all (moves.shift h same))

theorem sharp (moves : Balanced e) (cover : Deadline.Covers cases_) (high : Limit e cases_ n) : Budget e n where
  sufficient := by
    intro ts le
    apply Deadline.enough
    apply moves.enough (ts := List.replicate ts.length 0) (by simp)
    intro b
    obtain ⟨pre,mem,r,rfl⟩ := cover b
    obtain ⟨k,ge,run⟩ := high.2 pre mem
    exact (run.returns r).mpr (Nat.le_trans ge le)
  necessary := by
    intro ts fresh all
    obtain ⟨pre,_,time⟩ := high.1
    apply (time.returns marker).mp
    exact moves.enough (by simp) (Deadline.required moves.ready fresh all) _

/-- The longest left-priority time among exhaustive grant
    prefixes equals the deadline for all physical orders. -/
theorem measure_iff (ready : Balanced e) (known : Times e cases_) :
    Deadline.measure e cases_ (List.replicate ticks 0) = some n ↔ Budget e n ∧ n ≤ ticks := by
  have all_ : Deadline.measure e cases_ (List.replicate ticks 0) = some n ↔ Limit e cases_ n ∧ n ≤ ticks :=
    limit_iff (time := Deadline.Serial e) fun pre mem _ => Deadline.serial_iff (known.all pre mem)
  rw [all_]
  constructor
  · rintro ⟨high,size⟩; exact ⟨sharp ready known.covers high,size⟩
  · rintro ⟨bound,len⟩
    obtain ⟨_,high⟩ := known.exists_
    exact ⟨(Admission.Threshold.unique (sharp ready known.covers high) bound) ▸ high,len⟩

theorem ends (bound : Budget e n) (path_ : e.path b ts t s r) (len : n ≤ ts.length) : phase t ≠ .live := by
  obtain ⟨ys,f,eq,go⟩ := path_.reproducible
  obtain ⟨tag,_,_,_,done⟩ := bound.sufficient ys (eq.symm ▸ len) (timed f)
  rw [(Prod.mk.inj (Except.ok.inj (go.symm.trans done))).1]
  cases tag <;> intro h <;> cases h

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
