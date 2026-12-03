-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Audit

/-! # The provider receipt at the selected leaf

    A pending request recovers its source instruction, ABI and
    formal-to-actual routing. When the provider answers, the same
    task path identifies the resumed activation, and the receipt
    confines its edits and exchanges to the submitted arguments. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Hosted (focus)
open Vive.Compiler.Correspondence.Scheduling (Branch)

def describe (call : Hosted.Request p a) (w : World) : Request := ⟨call.callee.decl,call.actual,w.memory⟩

def Located (p : Checked) (w : World) (t : Task) (path : List Bool) (r : Request) (k : Continue) :=
  ∃ a, ∃ call : Hosted.Request p a, focus path t = some a ∧ r = describe call w ∧
    ∀ out, focus path (k (some out)).1 = some (call.resume out) ∧
      (k (some out)).2 = {w with memory := out.mem}

private theorem Located.nested (b : Branch) (h : Located p w t path r k) :
    Located p w (b.place t) ((b.side == .right)::path) r (b.nest ∘ k) := by
  obtain ⟨a,call,at_,same,after⟩ := h
  obtain ⟨_,_,_,side,_⟩ := b
  cases side <;> exact ⟨a,call,at_,same,after⟩

theorem Issued.located (h : Issued p w t path r k) (control : Hosted.Control p names mode)
    (seen : Hosted.Visits src p names policy root args t) : Located p w t path r k := by
  induction h generalizing root args with
  | here site pre found leaf =>
    cases seen with | active live =>
      have shape := live.site
      let call := Hosted.requestAt control (control.body shape.known) shape.typed.1
        (fun s f p => (shape.call s f p).2) site pre found leaf
      exact ⟨_,call,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | nested b _ ih =>
    apply Located.nested b
    obtain ⟨_,_,_,side,_⟩ := b
    cases side <;> simp only [Branch.place] at seen <;> cases seen with | joining _ _ _ _ l r => first | exact ih l | exact ih r

variable {σ : Type} {driver : Driver σ} {bond : σ → Credit} {host : σ} {c : Plan p name src}

private theorem returned_focus (path : List Bool) : focus path (.returned out held banks) = none := by
  cases path <;> simp [focus]

theorem Plan.pending (needs : Needs c.method p c.root args mem (bond host))
    (h : c.history bond driver cfg policy allow args mem host ticks u v after)
    (query : inspect p cfg policy i v u (allow i) = .ok (u,v,some r)) :
    ∃ path k, Issued p v u path r k ∧ Located p v u path r k ∧ Uses p cfg policy i (allow i) u v r k := by
  cases interaction query with
  | call loc uses =>
    refine ⟨_,_,loc,?_,uses⟩
    rcases c.record needs h with ⟨seen,_⟩ | ⟨_,_,_,_,stop⟩
    · exact loc.located c.control seen
    · obtain ⟨_,_,focus,_⟩ := loc.location
      cases stop
      simp [returned_focus] at focus

def Received (driver : Driver σ) (p : Checked) (u : Task) (w : World) (before : σ) (r : Request)
    (out : Effect) (after : σ) (last : Task) (v : World) :=
  ∃ path a, ∃ call : Hosted.Request p a, focus path u = some a ∧ r = describe call w ∧
    Hosted.Receipt driver call w.memory before out after ∧ focus path last = some (call.resume out) ∧
    v = {w with memory := out.mem}

theorem Plan.receipt (needs : Needs c.method p c.root args mem (bond host))
    (h : c.history bond driver cfg policy allow args mem host ticks u w before)
    (query : inspect p cfg policy i w u (allow i) = .ok (u,w,some r))
    (reply : r.reply driver before = .ok (some out,after)) (ok : r.valid p (some out)) :
    ∃ last v, Hosted.step driver p cfg policy i (w,before) u (allow i) = .ok (last,v,after) ∧
      Received driver p u w before r out after last v := by
  obtain ⟨path,k,_,⟨a,call,here,rfl,result⟩,use_⟩ := Plan.pending needs h query
  refine ⟨(k (some out)).1,(k (some out)).2,?_,path,a,call,here,rfl,⟨reply,ok _ rfl⟩,result _⟩
  rw [use_,reply]
  rfl

end ViveProofs.Concurrency.External
