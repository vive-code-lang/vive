-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Action

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions} {x : Memory × σ}

variable (site : Parallel.site f.proc f.pc = .ok fork)
include site

theorem start (yes : e.accepts pol x f) (left : Machine.findProc p fork.left.name = .ok lp)
    (right : Machine.findProc p fork.right.name = .ok rp) :
    pulse (e.action p cfg pol) (current f stack x)
      (.join ⟨parked f fork,stack⟩ fork (.live ⟨Machine.frame lp (gather f.slots fork.left),[]⟩)
        (.live ⟨Machine.frame rp (gather f.slots fork.right),[]⟩),e.consume f x) :=
  extend (a := ⟨f,stack⟩) (x := x) (ordinary (ParallelReturn.site_calls _ _ _ site).2.1) (Serial.launch site yes left right)

theorem declined (no : e.accepts pol x f = false) :
    pulse (e.action p cfg pol) (current f stack x) (current {f with pc := fork.unstarted} stack (e.consume f x)) :=
  extend (a := ⟨f,stack⟩) (x := x) (ordinary (ParallelReturn.site_calls _ _ _ site).2.1) (Serial.deny site no)

variable (guard : Interleaving.serialGate f.proc.decl.body[f.pc]!.totalFork fork.leftPC fork.unstarted)
include guard

theorem dispatch : e.step p pol f ks x.1 x.2
    (.next {f with pc := if e.accepts pol x f then fork.leftPC else fork.unstarted} ks (e.consume f x).1)
    (e.consume f x).2 := by
  refine local_step ?_
  rw [ParallelReturn.site_dispatch p _ _ site]
  cases yes : e.accepts pol x f
  · rw [(Bool.or_eq_false_iff.mp yes).1]
    rfl
  · rw [Interleaving.serial_start guard yes]
    rfl

end ViveProofs.Scheduling.Admission.Dynamic.Engine
