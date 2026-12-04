-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Traversal
import Vive.Core.Reference.Provider.Request

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
open ViveProofs.Concurrency.Serial (Known Within)

abbrev Poller (σ : Type) := NativeLeaf → Slots → Memory → σ → Result (Option Effect × σ)

/-- The decisions and optional polling service used during a
    worker execution. The cursor advances when the live frame
    requests a discretionary launch. -/
structure Engine (σ : Type) where
  stream : σ → Bits
  draw : σ → σ
  service : Option (Poller σ)

namespace Engine

def fixed : Engine Bits := ⟨id,Bits.tail,none⟩

def choose (e : Engine σ) (pol : RunPolicy) (f : Frame) (x : σ) := mode pol f (e.stream x)
def after (e : Engine σ) (f : Frame) (x : σ) := if request f then e.draw x else x

def ask (e : Engine σ) (p : Checked) (f : Frame) : Option (Request p f × Poller σ) := do
  let poll ← e.service
  let q ← request? p f
  return (q,poll)

variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}

def answer (q : Request p f) (ks : List Continuation) (m : Memory) : Option Effect → Next
  | none => .next f ks m
  | some out => .next (q.continue_ out) ks out.mem

def query (q : Request p f) (poll : Poller σ) (ks : List Continuation) (m : Memory) (x : σ) :=
  (poll q.leaf q.values m x).map fun res => (answer q ks m res.1,res.2)

def step (e : Engine σ) (p : Checked) (pol : RunPolicy) : Rule σ :=
  fun f ks m x out y =>
    match e.ask p f with
    | none => Machine.advance p (e.choose pol f x) f ks m = .ok out ∧ y = e.after f x
    | some (q,poll) => query q poll ks m x = .ok (out,y)

theorem fixed_step : fixed.step p pol = Transition p pol := rfl

abbrev Passage (e : Engine σ) (p : Checked) (pol : RunPolicy) := Traversal (e.step p pol)

theorem silent (ok : Machine.advance p policy f ks m = .ok v) : e.ask p f = none := by
  cases h : e.ask p f
  · rfl
  rename_i probe
  obtain ⟨err,fail⟩ := probe.1.pending (policy := policy) (stack := ks) (m := m)
  rw [ok] at fail
  cases fail

theorem local_step (ok : Machine.advance p (e.choose pol f x) f ks m = .ok v) :
    e.step p pol f ks m x v (e.after f x) := by
  rw [step,silent ok]
  exact ⟨ok,rfl⟩

theorem received (q : Request p f) (has : e.service = some send) :
    e.step p pol f ks m x out y ↔ ∃ val, send q.leaf q.values m x = .ok (val,y) ∧ out = answer q ks m val := by
  have hit : e.ask p f = some (q,send) := by simp [ask,has,q.selected]
  rw [step,hit]
  change query _ _ _ _ _ = _ ↔ _
  unfold query
  cases h : send q.leaf q.values m x <;> simp [Except.map,eq_comm]
  rename_i pair
  obtain ⟨val,s⟩ := pair
  simp [and_assoc,eq_comm]
  exact and_comm

theorem within {P : CheckedProc → Prop} (s : e.step p pol f ks m x (.next g stack u) z)
    (k : Within P f ks) (ok : ViveProofs.Concurrency.Serial.Closed p P) : Within P g stack := by
  unfold step at s
  cases on : e.ask p f <;> rw [on] at s
  · exact k.follow ok s.1
  rename_i pair
  obtain ⟨q,send⟩ := pair
  change query q send ks m x = .ok _ at s
  unfold query at s
  cases offer : send q.leaf q.values m x <;> simp [offer,Except.map] at s
  rename_i pair
  obtain ⟨val,h⟩ := pair
  cases val <;> cases s.1 <;> exact k

theorem keeps (s : e.step p pol f ks m x (.next g stack u) z) (k : Known p f ks) : Known p g stack :=
  within s k (fun _ _ found => List.mem_of_find?_eq_some (Provider.resolved found))

end Engine

end ViveProofs.Scheduling.Admission.Dynamic
