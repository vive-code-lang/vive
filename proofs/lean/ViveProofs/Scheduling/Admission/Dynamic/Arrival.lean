-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Checkpoint

namespace ViveProofs.Scheduling.Admission.Dynamic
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
open Interference (Chain)
open Checkpoint (arrived redirect)

namespace Session
variable {e : Session σ} {v : Projection σ κ ρ} {op : Projection.Operation κ}

def AllOrders (e : Session σ) := ∀ {t s bits i u z}, e.Seen t s → e.step i s t bits = .ok (u,z) →
  ∀ j, ∃ k w, e.step j s t bits = .ok (k,w)

theorem allOrders (ready : e.ready e.start e.initial) : e.AllOrders :=
  fun seen_ _ _ => (seen_.ready ready).now _ _

variable (ok : e.Consistent v op) (all : e.AllOrders)
include ok all

/-- A projected path to a point outside a join can be
    realized on every order with the same number of turns. -/
theorem Consistent.arrive (target_ : Checkpoint.single dest.1) (ts : List Nat)
    (chain : Chain (e.reduction v op) (v.data t s bits) ts.length dest) (seen_ : e.Seen t s) :
    ∃ task z b, e.follows t s bits ts task z b ∧ v.data task z b = dest := by
  induction ts generalizing t s bits with
  | nil => exact ⟨_,_,_,.nil,chain.zero⟩
  | cons tick ts ih =>
    have one : ∃ i y, Projection.follows op i (v.data t s bits) y := by
      cases chain with
      | next edge _ => obtain ⟨_,i,h⟩ := edge; exact ⟨i,_,h⟩
    obtain ⟨i,y,first_⟩ := one
    obtain ⟨_,_,possible,_⟩ := ok.toTracks.actual seen_ first_
    obtain ⟨u,x,visit⟩ := all seen_ possible tick
    have live : phase t = .live := (Interference.phase_job t).symm.trans (Move.live first_)
    have new_ := (ok.toTracks.advance seen_ live visit).1
    have start_ : e.reduction v op (v.data t s bits) (v.data u x (bits.next (asked tick t))) := ⟨⟨_,_,_,seen_,rfl⟩,_,new_⟩
    have steps := redirect ok.diamond (arrived target_) chain start_
    obtain ⟨k,z,b,r,eq⟩ := ih steps (seen_.after visit)
    exact ⟨k,z,b,.cons visit r,eq⟩

theorem Consistent.same_index (single_ : Checkpoint.single (job t)) (live : phase t = .live)
    (path : e.path b xs t s tail) {ys : List Nat} (len : ys.length = xs.length) :
    ∃ u z r, e.path b ys u z r ∧ v.data u z r = v.data t s tail := by
  obtain ⟨k,_,count,chain,_⟩ := ok.toTracks.history path
  rw [count live,←len] at chain
  exact ok.arrive all single_ ys chain e.initial_seen

end Session

end ViveProofs.Scheduling.Admission.Dynamic
