-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Forecast
import ViveProofs.Scheduling.Admission.Dynamic.External.Affordable

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}
open Scheduler (World Task Activation)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy}


theorem Signals.then_ {r : Result α} {f : α → Result β}
    (one : Signals reason h k r v) (more : Signals reason k last (f v) z) :
    Signals reason h last (r.bind f) z := by
  refine ⟨fun key eq => more.1 key (one.1 key eq),fun start => ?_⟩
  rw [one.2 start]
  cases tag_ : reason k with
  | none => exact more.2 tag_
  | some msg => rw [more.1 msg tag_]; rfl

namespace Test
variable (law : Test p tested d project_ reason)
include law

theorem visit (one : Hosted.step tested p cfg pol i (w,h) t f = .ok (u,v,k)) :
    Signals reason h k (Hosted.step d p cfg pol i (w,project_ h) t f) (u,v,project_ k) := by
  have at_ : take tested p cfg pol i (w,h) t (record i t f History.marker) = _ := recorded.trans one
  simpa only [recorded] using law.turn at_

/-- The trace of one concrete schedule and voter transfers
    through the first diagnostic of a recovering supplier. -/
theorem schedule (done : Hosted.run tested p cfg pol t (w,h) ticks vote = .ok (u,v,k)) :
    Signals reason h k (Hosted.run d p cfg pol t (w,project_ h) ticks vote) (u,v,project_ k) := by
  induction ticks generalizing t w h with
  | nil => cases done; exact .local_
  | cons i ts ih =>
    obtain ⟨⟨t',w',mid⟩,one,more⟩ := Result.bind_ok done
    exact (law.visit one).then_ (f := fun q => Hosted.run d p cfg pol q.1 q.2 ts vote) (ih more)

end Test

def consequence (project_ : τ → σ) (reason : τ → Option String) (out : Output τ) : Result (Output σ) :=
  (reason out.2.2).elim (.ok (out.1,out.2.1,project_ out.2.2)) .error

def Received (p : Checked) (q : CheckedProc) (d : Hosted.Driver σ) (cfg : RunOptions) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (h : σ) (ts : List Nat) (vote : Nat → Activation → Bool) : Result (Output σ) → Prop
  | .error msg => (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h).run ts vote = .error msg
  | .ok (v,n,k) => ResultAt p q d cfg pol xs m h v n k ts vote

theorem Test.received (law : Test p tested d project_ reason) (clear : reason h = none)
    (done : ResultAt p q tested cfg pol xs m h v n k ts vote) :
    Received p q d cfg pol xs m (project_ h) ts vote (consequence project_ reason (v,n,k)) := by
  obtain ⟨fit,slots,hs,bs,w,run,mem,fields⟩ := done
  have go := (law.schedule run).2 clear
  unfold consequence
  dsimp only
  cases key : reason k <;> rw [key] at go
  · exact ⟨fit,slots,hs,bs,w,go,mem,fields⟩
  · exact go

theorem Received.unique (a : Received p q d cfg pol xs m h ts vote out)
    (b : Received p q d cfg pol xs m h ts vote other_) : out = other_ := by
  cases out with
  | error u =>
    cases other_ with
    | error v => rw [Except.error.inj (a.symm.trans b)]
    | ok out =>
      obtain ⟨_,_,_⟩ := out
      obtain ⟨_,_,_,_,_,go,_⟩ := b
      cases a.symm.trans go
  | ok out =>
    obtain ⟨u,n,k⟩ := out
    obtain ⟨_,_,_,_,w,go,mem,fields,_⟩ := a
    cases other_ with
    | error => cases go.symm.trans b
    | ok res =>
      obtain ⟨v,z,x⟩ := res
      obtain ⟨_,_,_,_,y,run,mem',more,_⟩ := b
      obtain ⟨task,rfl,rfl⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj (Except.ok.inj (go.symm.trans run)))
      obtain ⟨flag,rfl⟩ := Machine.Stop.returned.inj (Task.returned.inj task).1
      rw [Lexical.emitted.unique fields more flag,mem.symm.trans mem']

end ViveProofs.Scheduling.Admission.Dynamic.External
