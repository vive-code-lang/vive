-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Quiet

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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}

def inStore (n : Memory) (reply : Option Effect × σ) := (reply.1.map (fun v => {v with mem := n}),reply.2)

/-- Replacing program memory leaves the supplier's own state,
    returned words and status intact. Its reply passes through
    the program memory it received. -/
def Portable (poll : Poller σ) := ∀ key args m h n,
  poll key args n h = (poll key args m h).map (inStore n)

theorem ask_iff {f : Machine.Frame} (q : Request p f) :
    (engine poll).ask p f = some (q,supplied poll) := by simp [Engine.ask,engine,q.selected]

private def update {a : Thread} (q : Request p a.frame) (m : Memory) (b : Bits) (val : Option Effect × σ) :=
  Engine.viewed (Engine.answer q a.stack m val.1,(b,val.2))

theorem polled {a : Thread} (q : Request p a.frame) :
    (engine poll).action p cfg policy a (m,b,h) = (poll q.leaf q.values m h).map (update q m b) := by
  rw [Engine.action,ask_iff q]
  dsimp [Engine.query,supplied]
  cases poll _ _ _ _ <;> rfl

theorem Portable.moves {a : Thread} (port : Portable poll) (q : Request p a.frame)
    (go : (engine poll).action p cfg policy a (m,b,h) = .ok (u,n,r,k)) :
    n = m ∧ r = b ∧ ∀ n' r', (engine poll).action p cfg policy a (n',r',h) = .ok (u,n',r',k) := by
  rw [polled q,port _ _ m _ m] at go
  cases reply_ : poll q.leaf q.values m h <;> rw [reply_] at go
  · contradiction
  rename_i pair
  obtain ⟨val,s⟩ := pair
  cases val <;> cases go <;> refine ⟨rfl,rfl,?_⟩ <;> intro v b' <;>
    rw [polled q,port _ _ _ _ v,reply_] <;> rfl

theorem Portable.commute {a c : Thread} (port : Portable poll) (q : Request p a.frame)
    (other : (engine poll).ask p c.frame = none) : Commute ((engine poll).action p cfg policy) a c (m,b,h) := by
  rintro u v ⟨n,r,k⟩ ⟨o,s,z⟩ first_ second
  obtain ⟨nm,rb,replay⟩ := port.moves q first_
  obtain ⟨go,stay⟩ := (implicit_ other).mp second
  subst n; subst r; subst z
  exact ⟨(o,s,k),(implicit_ other).mpr ⟨go,rfl⟩,replay o s⟩

/-- Concurrent suppliers retain their own reply across the
    other poll, and their host updates commute. -/
def Joint (poll : Poller σ) (left right : NativeLeaf) :=
  ∀ args₁ args₂ m x a b s t, poll left args₁ m x = .ok (a,s) → poll right args₂ m x = .ok (b,t) →
    ∃ z, poll right args₂ m s = .ok (b,z) ∧ poll left args₁ m t = .ok (a,z)

private theorem exchange {a : Thread} (q : Request p a.frame)
    (go : (engine poll).action p cfg policy a (m,b,h) = .ok (u,n,r,k)) :
    ∃ reply, poll q.leaf q.values m h = .ok (reply,k) ∧ ∀ h' k',
      poll q.leaf q.values m h' = .ok (reply,k') → (engine poll).action p cfg policy a (m,b,h') = .ok (u,n,r,k') := by
  rw [polled q] at go
  cases reply_ : poll q.leaf q.values m h <;> rw [reply_] at go
  · contradiction
  rename_i pair
  obtain ⟨val,s⟩ := pair
  cases go
  exact ⟨val,rfl,fun _ _ v => by rw [polled q,v]; rfl⟩

theorem Joint.commute {a c : Thread} (A : Request p a.frame) (B : Request p c.frame)
    (ok : Joint poll A.leaf B.leaf) (port : Portable poll) : Commute ((engine poll).action p cfg policy) a c (m,b,h) := by
  rintro u v ⟨n,r,k⟩ ⟨o,s,z⟩ first_ second
  obtain ⟨nm,rb,_⟩ := port.moves A first_
  obtain ⟨om,sb,_⟩ := port.moves B second
  subst n; subst o; subst r; subst s
  obtain ⟨x,one,run⟩ := exchange A first_
  obtain ⟨y,two,go⟩ := exchange B second
  obtain ⟨_,l,t⟩ := ok _ _ _ _ _ _ _ _ one two
  exact ⟨_,go _ _ l,run _ _ t⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
