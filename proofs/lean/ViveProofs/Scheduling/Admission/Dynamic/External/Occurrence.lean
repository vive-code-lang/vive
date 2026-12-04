-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Sequence
import ViveProofs.Scheduling.Admission.Dynamic.External.Root
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Arrival

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep.Intent (seeks)
open Scheduler (Activation)
open Provider.Replay (Request)

abbrev Notice (σ : Type) := NativeLeaf → Slots → Memory → σ → Prop

def watch (f : Notice σ) : Wants σ := fun leaf args x => f leaf args x.1 x.2.2

def AtTurn (e : Session σ) (f : Notice σ) (ticks : List Nat) (vote : Nat → Activation → Bool) :=
  ∃ a w h, e.run ticks vote = .ok (.active a,w,h) ∧ ∃ q : Request e.graph a.frame, f q.leaf q.values w.memory h

def SelectedAt (e : Session σ) (f : Notice σ) (ticks : List Nat) (vote : Nat → Activation → Bool) :=
  ∃ t w h i a, e.run ticks vote = .ok (t,w,h) ∧ pick i t = some a ∧ ∃ q : Request e.graph a.frame, f q.leaf q.values w.memory h

def Occurred (e : Session σ) (f : Notice σ) := ∃ ticks vote, SelectedAt e f ticks vote

theorem AtTurn.selected {e : Session σ} (r : AtTurn e f ticks vote) : SelectedAt e f ticks vote := by
  obtain ⟨a,w,h,run,ask⟩ := r
  exact ⟨_,w,h,0,a,run,rfl,ask⟩

theorem at_turn {e : Session σ} {f : Notice σ} (distinct : ticks.Nodup) (point : Probes e (watch f) b ticks) :
    ∃ vote, AtTurn e f ticks vote := by
  obtain ⟨a,w,h,k,run,q,hit⟩ := point.active
  obtain ⟨vote,seen⟩ := (same_ticks distinct).mpr ⟨b,k,run⟩
  exact ⟨vote,a,w,h,seen,q,hit⟩

theorem tracked {e : Session σ} {f : Notice σ} (go : AtTurn e f ticks vote) : ∃ b, Probes e (watch f) b ticks := by
  obtain ⟨a,w,h,run,q,hit⟩ := go
  obtain ⟨bits,path⟩ := scripted run (fun _ => true)
  exact ⟨bits,a.frame,a.stack,(w.memory,(fun _ => true),h),⟨a,w,path,rfl,rfl,rfl⟩,q,hit⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Separated xs) (fit : aligned c.proc xs)

include c ok service law fit

theorem register {x : Store σ} (f : Notice σ) (found : seeks (source src pol (settled poll)) (during poll (watch f)).intent name xs x) :
    ∃ k, ∀ ticks : List Nat, ticks.Nodup → ticks.length = k → ∃ voter, AtTurn (c.session d cfg pol xs x.1 x.2.2) f ticks voter := by
  obtain ⟨k,all⟩ := (c.positions (cfg := cfg) ok service law fit (watch f)).mp found
  exact ⟨k,fun _ fresh time => at_turn fresh (all _ time)⟩

omit law ok in
theorem queried (solo : outside p) (reach : SelectedAt (c.session d cfg pol xs m h) f ticks vote) :
    AtTurn (c.session d cfg pol xs m h) f ticks vote := by
  obtain ⟨t,w,h',i,a,go,chosen,q,hit⟩ := reach
  have saw : (c.session d cfg pol xs m h).Seen t (w,h') := ⟨ticks,vote,go⟩
  have root := outside.root solo (c.visits fit service.replies saw) chosen q
  subst t
  exact ⟨a,w,h',go,q,hit⟩

omit law in
/-- Lexically reachable native polls, including the current
    host state after prior waits, are precisely those some actual
    schedule and voter can issue. A stock order always suffices. -/
theorem requests (solo : outside p) (apart : c.Protected xs) (f : Notice σ) :
    (∃ b, seeks (source src pol (settled poll)) (during poll (watch f)).intent name xs (m,b,h)) ↔
      Occurred (c.session d cfg pol xs m h) f := by
  let e := c.session d cfg pol xs m h
  have moves : Ballots.Movable e poll := Ballots.mobility c fit service apart (.inl solo)
  have model : Model e poll := c.coupled fit service
  constructor
  · rintro ⟨b,seen_⟩
    obtain ⟨i,reached⟩ := (c.probes_left (cfg := cfg) ok service solo fit (watch f)).mp seen_
    obtain ⟨_,at_⟩ := Ballots.probe (ys := List.range i) model moves reached (by simp)
    obtain ⟨vote,hit⟩ := at_turn List.nodup_range at_
    exact ⟨_,vote,hit.selected⟩
  · rintro ⟨ticks,vote,hit⟩
    obtain ⟨b,run⟩ := tracked (c.queried service fit solo hit)
    obtain ⟨b',at_⟩ := Ballots.probe (ys := List.replicate ticks.length 0) model moves run (by simp)
    exact ⟨b',(c.probes_left (x := (m,b',h)) (cfg := cfg) ok service solo fit _).mpr ⟨_,at_⟩⟩

theorem issued (f : Notice σ) :
    (∃ b, seeks (source src pol (settled poll)) (during poll (watch f)).intent name xs (m,b,h)) ↔
      Occurred (c.session d cfg pol xs m h) f :=
  c.requests ok service fit law.1 (c.protected_ law.2) f

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
