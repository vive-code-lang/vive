-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Action
import ViveProofs.Scheduling.Admission.Dynamic.Ready
import Vive.Compiler.Correspondence.Tasks.History.Visit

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
open Vive.Compiler.Correspondence.Tasks.History (child)

/-- The deciding state seen by the worker model and the part
    of the surrounding host state retained through a turn. -/
structure Projection (σ κ ρ : Type) where
  cursor : Bits → σ → κ
  retained : σ → ρ

namespace Projection
abbrev Value (κ : Type) := Serial.StateWith (Memory × κ)
abbrev Operation (κ : Type) := Interference.Action (Memory × κ)

def closed : Projection σ Bits σ := ⟨fun b _ => b,id⟩
def hosted : Projection σ (Bits × σ) Unit := ⟨Prod.mk,fun _ => ()⟩

def data (v : Projection σ κ ρ) (t : Task) (s : World × σ) (bits : Bits) : Value κ :=
  (job t,s.1.memory,v.cursor bits s.2)

def follows (op : Operation κ) (tick : Nat) (x y : Value κ) := Move op tick x.1 x.2 y.1 y.2

theorem follows.unique (left : follows op i x y) (right : follows op i x other_) : y = other_ :=
  Prod.ext (Move.unique left right).1 (Move.unique left right).2

def transfer (v : Projection σ κ ρ) (op : Operation κ) (i : Nat) (t : Task) (s : World × σ)
    (bits : Bits) (u : Task) (z : World × σ) :=
  follows op i (v.data t s bits) (v.data u z (bits.next (asked i t))) ∧ v.retained z.2 = v.retained s.2

variable {v : Projection σ κ ρ} {op : Operation κ}

private theorem collect (skip : ∀ side, turn i l r ≠ .child side) (safe : Clean (job l) ∧ Clean (job r))
    (ran : take d p cfg policy i s (.joining a site cut l r) bits = .ok (u,z)) :
    v.transfer op i (.joining a site cut l r) s bits u z := by
  induction l using forms <;> induction r using forms
  all_goals first
    | exact (skip _ rfl).elim
    | exact False.elim safe.1
    | exact False.elim safe.2
    | obtain ⟨_,_,done⟩ := Result.bind_ok ran; cases done; exact ⟨.collect,rfl⟩

/-- A projection of a single active leaf suffices to project
    the whole tree through its selected branch and through a
    completed join. The choice is consumed at the chosen leaf. -/
theorem project
    (leaf : ∀ {i a u}, supports (thread a) → take d p cfg policy i s (.active a) bits = .ok (u,z) →
      v.transfer op i (.active a) s bits u z)
    (live : phase t = .live) (clean : Clean (job t))
    (allow : ∀ a ∈ leaves (job t), supports a) (ran : take d p cfg policy i s t bits = .ok (u,z)) :
    v.transfer op i t s bits u z := by
  induction t generalizing i u with
  | active a => exact leaf (allow _ List.mem_cons_self) ran
  | returned result_ _ _ => cases result_ <;> contradiction
  | joining a site cut l r il ir =>
    cases sel : turn i l r with
    | child side =>
      cases side <;> simp only [transfer,asked,pick,sel]
      · obtain ⟨u,step,rfl⟩ := child (b := ⟨a,site,cut,.left,r⟩) sel ran
        obtain ⟨left,kept⟩ := il (Confluence.childLeft sel) clean.1 (fun f h => allow f (List.mem_append_left _ h)) step
        exact ⟨.left ((Interference.turn_job ..).trans sel) left,kept⟩
      · obtain ⟨u,step,rfl⟩ := child (b := ⟨a,site,cut,.right,l⟩) sel ran
        obtain ⟨right,kept⟩ := ir (Confluence.childRight sel) clean.2 (fun f h => allow f (List.mem_append_right _ h)) step
        exact ⟨.right ((Interference.turn_job ..).trans sel) right,kept⟩
    | collect | propagate => exact collect (fun _ => by rw [sel]; simp) clean ran

end Projection

end ViveProofs.Scheduling.Admission.Dynamic
