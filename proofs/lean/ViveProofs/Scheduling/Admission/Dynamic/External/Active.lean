-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Tick
import ViveProofs.Scheduling.Admission.Dynamic.Project

namespace ViveProofs.Scheduling.Admission.Dynamic.External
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
open Provider.Replay (Request)

def driver (poll : Poller σ) : Hosted.Driver σ := fun proc args m s =>
  match proc.nativeLeaf with
  | none => .error "expected a native procedure"
  | some leaf => poll leaf args m s

/-- The driver represents the named supplier for the native
    declarations that this graph can resolve. -/
def Linked (p : Checked) (d : Hosted.Driver σ) (poll : Poller σ) :=
  ∀ {name q leaf}, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf → d q.decl = poll leaf

theorem driver.linked (poll : Poller σ) : Linked p (driver poll) poll := by
  intro _ _ _ _ h
  funext args m s
  simp [driver,h]

variable {poll : Poller σ} {a : Activation}

theorem activity (go : take d p cfg policy i (w,h) (.active a) b = .ok (u,n,k)) :
    Hosted.Activity d p cfg (mode policy a.frame b) a w h u n k := by
  rw [←adjusted]
  change Hosted.select d p cfg policy (fun _ => b 0) a (w,h) = _ at go
  unfold adjust
  change (if ViveProofs.Scheduling.Admission.gate a && !mandatory a && !b 0 then _ else _) = _ at go
  split at go
  · rename_i on
    simp only [on,↓reduceIte]
    cases ok : Scheduler.active p cfg {policy with admitParallel := false} a w <;> simp only [ok,Except.map] at go
    · contradiction
    cases go
    exact .ordinary ok
  · rename_i off
    simp only [off,↓reduceIte]
    unfold Hosted.advance at go
    cases v : Hosted.observe d p cfg policy a w h <;> simp only [v,Except.map] at go
    · contradiction
    rename_i report
    have := report.property
    rw [Except.ok.inj go] at this
    exact this

private theorem no_issue (go : Interference.advance p cfg policy (thread a) m = .ok v) :
    (engine poll).ask p a.frame = none := by
  cases live : (engine poll).ask p a.frame
  · rfl
  rename_i pair
  let q := pair.1
  rw [Interference.agrees (a := thread a) q.site rfl] at go
  obtain ⟨msg,error⟩ := q.pending (policy := policy) (stack := a.stack) (m := m)
  change (Machine.advance p policy a.frame a.stack m).map _ = _ at go
  rw [error] at go
  cases go

private theorem observed (q : Request p a.frame)
    (reply : poll q.leaf q.values m h = .ok (val,k)) :
    Move ((engine poll).action p cfg policy) i (.live (thread a)) (m,bits,h)
      (Confluence.body (Engine.answer q a.stack m val))
      (Confluence.memory (Engine.answer q a.stack m val),bits.next (request a.frame),k) := by
  rw [ordinary q.site]
  have move : Attempt p policy poll a.frame a.stack m (bits,h) (Engine.answer q a.stack m val) (bits,k) :=
    (attempts q).mpr ⟨val,reply,rfl,rfl⟩
  have pulse := Engine.regular (cfg := cfg) (x := (m,bits,h)) (e := engine poll) q.site rfl move
  exact .act (first pulse)

theorem projects_active (linked : Linked p d poll) (allowed : supports (thread a))
    (go : take d p cfg policy i s (.active a) bits = .ok (u,z)) :
    Projection.hosted.transfer ((engine poll).action p cfg policy) i (.active a) s bits u z := by
  obtain ⟨w,h⟩ := s
  obtain ⟨n,k⟩ := z
  refine ⟨?_,rfl⟩
  change Move _ _ (.live _) (w.memory,bits,h) (job u) (n.memory,bits.next (request a.frame),k)
  cases activity go with
  | ordinary step =>
    have route := Interference.active allowed step
    rw [←after poll a.frame (bits,h)]
    exact Engine.extend (a := thread a) (e := engine poll) (x := (w.memory,bits,h)) (no_issue route) (.act route)
  | waiting site prep found native waiting =>
    rw [linked found native] at waiting
    exact observed (Request.mk _ _ _ _ _ _ _ _ _ _ site prep found native) waiting
  | returned site prep found native reply =>
    rw [linked found native] at reply
    exact observed (Request.mk _ _ _ _ _ _ _ _ _ _ site prep found native) reply

theorem projects (linked : Linked p d poll) (live : phase t = .live) (clean : Clean (job t))
    (allow : ∀ a ∈ leaves (job t), supports a) (go : take d p cfg policy i s t bits = .ok (u,z)) :
    Projection.hosted.transfer ((engine poll).action p cfg policy) i t s bits u z :=
  Projection.project (projects_active linked) live clean allow go

end ViveProofs.Scheduling.Admission.Dynamic.External
