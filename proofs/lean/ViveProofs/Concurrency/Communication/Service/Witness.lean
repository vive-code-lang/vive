-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Needs

/-! Symbolically execute the stock selector to get a first completed
    order for every configuration. The instruction budget bounds
    the search even for recursive procedures. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Vive.Compiler.Correspondence
open Interference.Full (Stock)
open Scheduling (Branch)

def selected (m : Memory) (i : Nat) : Task → Query
  | .active a => question a m
  | .returned .. => .fixed
  | .joining _ _ _ l r =>
    match Scheduling.turn i l r with
    | .child .left => selected m (i/2) l
    | .child .right => selected m (i/2) r
    | _ => .fixed

private theorem transfer {w : World} (eq : restrict (selected w.memory i t) c = restrict (selected w.memory i t) d)
    (ran : Scheduler.step p d (policy d) i w t = .ok (u,z)) :
    Scheduler.step p c (policy c) i w t = .ok (u,z) := by
  induction t generalizing i u with
  | active => exact (active eq).trans ran
  | returned => exact ran
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side <;> simp only [selected,h] at eq
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        obtain ⟨_,rfl,move⟩ := Routing.moved b h ran
        exact Interference.Full.nested (b := b) h (il eq move)
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        obtain ⟨_,rfl,move⟩ := Routing.moved b h ran
        exact Interference.Full.nested (b := b) h (ir eq move)
    | collect | propagate =>
      obtain ⟨rfl,all⟩ := Interference.Full.settled (fun _ => by rw [h]; simp) ran
      exact all _ _ _

def Ordinary (raw : Result Stock) := ∃ ok slots h b w, raw = .ok (.returned (.returned ok slots) h b,w)

private def Found (p : Checked) (i n : Nat) (t : Task) (w : World) (cfg : RunOptions) :=
  Ordinary (Schedule.run p cfg (policy cfg) t w (List.range' i n))

private def trace (p : Checked) (i n : Nat) (t : Task) (w : World) (h : Assumptions) :
    Result (PLift (Applicable h (Found p i n t w))) :=
  match t with
  | .returned (.returned ..) .. => .ok ⟨fun _ _ => ⟨_,_,_,_,_,Schedule.idle⟩⟩
  | .returned (.fault why) .. => .error why
  | node => match n with
    | 0 => .error "the service exhausted its instruction budget"
    | k+1 => branch h (selected w.memory i node) fun sample hs same =>
      match ran : Scheduler.step p sample (policy sample) i w node with
      | .error why => .error why
      | .ok (next,v) => do
        let more ← trace p (i+1) k next v hs
        return ⟨fun cfg ok => by
          unfold Found
          rw [List.range'_succ,Schedule.run,transfer (same cfg ok) ran]
          exact more.down cfg ok⟩

def witness (p : Checked) (n : Nat) (t : Task) (w : World) :
    Result (PLift (∀ cfg, Ordinary (Schedule.run p cfg (policy cfg) t w (List.range n)))) := do
  let checked ← trace p 0 n t w empty
  return ⟨by simpa only [List.range_eq_range'] using Applicable.start checked.down⟩

end ViveProofs.Concurrency.Communication.Service
