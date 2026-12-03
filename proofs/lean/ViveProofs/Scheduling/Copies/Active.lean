-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Frame
import ViveProofs.Scheduling.Copies.Sites

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

open Scheduler (Activation)
namespace Projection
variable (b : Projection copies original) {a : Activation}

private theorem fork (loc : a.frame.proc ∈ copies.procs) (hit : a.frame.proc.code[a.frame.pc]! = .step .joinStart y n)
    (run : Scheduler.active copies cfg policy a w = .ok out) :
    Scheduler.active original cfg policy (b.leaf a) w = .ok (b.pair out) := by
  simp only [Scheduler.active,leaf,frame,b.fetched loc,hit,redirect,b.header] at run ⊢
  split at run
  · rename_i denied
    cases run
    simp only [denied,↓reduceIte]; rfl
  · rename_i admit
    simp only [admit,↓reduceIte,pure_bind] at run ⊢
    obtain ⟨site,valid,done⟩ := Result.bind_ok run
    obtain ⟨_,left,done⟩ := Result.bind_ok done
    obtain ⟨_,first,lh⟩ := Result.bind_ok left
    cases lh
    obtain ⟨_,right,done⟩ := Result.bind_ok done
    obtain ⟨_,second,rh⟩ := Result.bind_ok right
    cases rh
    obtain ⟨⟨_,_⟩,assigned,done⟩ := Result.bind_ok done
    cases done
    simp only [Capabilities.forkCut,Machine.frame] at assigned
    simp only [b.forks _ loc valid,restore,b.resolves first,b.resolves second,bind,Except.bind,pure,Except.pure,
      Capabilities.forkCut,b.header,Machine.frame,b.slots,assigned]
    rfl

theorem active (loc : a.frame.proc ∈ copies.procs)
    (run : Scheduler.active copies cfg policy a w = .ok out) :
    Scheduler.active original cfg policy (b.leaf a) w = .ok (b.pair out) := by
  have same := b.fetched (pc := a.frame.pc) loc
  change (b.leaf a).frame.proc.code[(b.leaf a).frame.pc]! = _ at same
  have raw := run
  simp only [Scheduler.active,same] at run ⊢
  cases h : a.frame.proc.code[a.frame.pc]! with
  | step op y n =>
    cases op
    case joinStart =>
      have t := b.fork loc h raw
      simpa only [Scheduler.active,same,h] using t
    case bank => simp only [h] at run; simp only [redirect,b.bank,run]; rfl
    case protocol => simp only [h] at run; simp only [redirect,b.protocol,run]; rfl
    case choice => simp only [h] at run; cases run; rfl
    all_goals simp only [h] at run; exact b.advanceFrame loc run
  | _ => simp only [h] at run; exact b.advanceFrame loc run

end Projection

end ViveProofs.Scheduling.Copies
