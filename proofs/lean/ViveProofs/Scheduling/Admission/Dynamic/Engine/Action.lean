-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Local
import ViveProofs.Concurrency.Serial.Order

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions} {x : Memory × σ}

def consume (e : Engine σ) (f : Frame) (x : Memory × σ) := (x.1,e.after f x.2)
def accepts (e : Engine σ) (pol : RunPolicy) (x : Memory × σ) (f : Frame) := enabled (e.choose pol f x.2) f
def viewed (r : Machine.Next × σ) := (Confluence.body r.1,Confluence.memory r.1,r.2)

def action (e : Engine σ) (p : Checked) (cfg : RunOptions) (pol : RunPolicy) : Interference.Action (Memory × σ) := fun a x =>
  match e.ask p a.frame with
  | none => (Interference.advance p cfg (e.choose pol a.frame x.2) a x.1).map
      fun pair => (pair.1,pair.2,e.after a.frame x.2)
  | some (q,poll) => (query q poll a.stack x.1 x.2).map viewed

abbrev ordered (e : Engine σ) (p : Checked) (cfg : RunOptions) (pol : RunPolicy) := Steps (e.action p cfg pol)

private theorem issued (a : Thread) {v : Serial.StateWith (Memory × σ)} :
    Move (e.action p cfg pol) i (.live a) x v.1 v.2 ↔ e.action p cfg pol a x = .ok v := by
  constructor
  · rintro h; cases h; assumption
  · exact fun h => .act h

theorem plain (pc : f.proc.code[f.pc]? = some ins) (simple : Interference.direct ins) :
    pulse (e.action p cfg pol) (current f stack x) v ↔
      ∃ out r, e.step p pol f stack x.1 x.2 out r ∧ v = viewed (out,r) := by
  change Move _ _ (.live ⟨f,stack⟩) x _ _ ↔ _
  rw [issued]
  unfold action Engine.step
  dsimp only
  cases ask_ : e.ask p f with
  | none =>
    dsimp only
    rw [Interference.agrees (a := ⟨f,stack⟩) pc simple]
    dsimp only
    cases Machine.advance p (e.choose pol f x.2) f stack x.1 <;> simp [Except.map,viewed,and_assoc,eq_comm]
  | some pair =>
    obtain ⟨q,poll⟩ := pair
    dsimp only
    cases query q poll stack x.1 x.2
    · simp [Except.map]
    rename_i pair
    obtain ⟨out,r⟩ := pair
    simp [Except.map,and_assoc,eq_comm]

theorem missing_move (site : f.proc.code[f.pc]? = none) (go : pulse (e.action p cfg pol) (current f stack x) v) : False := by
  have h := (issued ⟨f,stack⟩).mp go
  simp [action,absent site,Interference.advance,site,Machine.advance,Except.map,bind,Except.bind,throw] at h

theorem regular (pc : f.proc.code[f.pc]? = some ins) (simple : Interference.direct ins)
    (run : e.step p pol f stack x.1 x.2 u b) : pulse (e.action p cfg pol) (current f stack x) (viewed (u,b)) :=
  (plain pc simple).mpr ⟨u,b,run,rfl⟩

theorem extend {a : Thread} (none_ : e.ask p a.frame = none)
    (step_ : Move (Interference.advance p cfg (e.choose pol a.frame x.2)) i (.live a) x.1 u m) :
    Move (e.action p cfg pol) i (.live a) x u (m,(e.consume a.frame x).2) := by
  cases step_ with
  | act hit => exact .act (by rw [action,none_,hit]; rfl)

theorem lower {a : Thread} (none_ : e.ask p a.frame = none) (h : Move (e.action p cfg pol) i (.live a) x u y) :
    Interference.advance p cfg (e.choose pol a.frame x.2) a x.1 = .ok (u,y.1) ∧ y.2 = (e.consume a.frame x).2 := by
  cases h with
  | act hit =>
    rw [action,none_] at hit
    cases v : Interference.advance p cfg (e.choose pol a.frame x.2) a x.1 <;> simp only [v,Except.map] at hit
    · contradiction
    cases hit
    exact ⟨rfl,rfl⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
