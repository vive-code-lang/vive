-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Passage
import ViveProofs.Concurrency.Serial.Order

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions}

def consume (f : Frame) (x : State) : State := (x.1,x.2.next (request f))

def action (p : Checked) (cfg : RunOptions) (pol : RunPolicy) : Interference.Action State := fun a x =>
  (Interference.advance p cfg (mode pol a.frame x.2) a x.1).map fun pair => (pair.1,pair.2,(consume a.frame x).2)

abbrev ordered (p : Checked) (cfg : RunOptions) (pol : RunPolicy) := Steps (action p cfg pol)

theorem first {a : Thread} {op : Interference.Action σ} (s : Move op i (.live a) x u z) : op a x = .ok (u,z) := by
  cases s; assumption

theorem extend {a : Thread} {x : State} (s : Move (Interference.advance p cfg (mode pol a.frame x.2)) i (.live a) x.1 u m) :
    Move (action p cfg pol) i (.live a) x u (m,(consume a.frame x).2) :=
  .act (by rw [action,first s]; rfl)

theorem lower {a : Thread} (h : Move (action p cfg pol) i (.live a) x u y) :
    Interference.advance p cfg (mode pol a.frame x.2) a x.1 = .ok (u,y.1) ∧ y.2 = (consume a.frame x).2 := by
  have run := first h
  unfold action at run
  cases v : Interference.advance p cfg (mode pol a.frame x.2) a x.1 <;> simp only [v,Except.map] at run
  · contradiction
  cases run
  exact ⟨rfl,rfl⟩

variable {x : State}

theorem regular (pc : f.proc.code[f.pc]? = some ins) (plain : Interference.direct ins)
    (run : Transition p pol f stack x.1 x.2 u b) :
    pulse (action p cfg pol) (current f stack x) (Confluence.body u,Confluence.memory u,b) := by
  rw [run.2]
  exact extend (a := ⟨f,stack⟩) (x := x) (Serial.regular pc plain run.1)

def accepts (pol : RunPolicy) (x : State) (f : Frame) := enabled (mode pol f x.2) f

variable (site : Parallel.site f.proc f.pc = .ok fork)
include site

theorem start (yes : accepts pol x f) (left : Machine.findProc p fork.left.name = .ok lp)
    (right : Machine.findProc p fork.right.name = .ok rp) :
    pulse (action p cfg pol) (current f stack x)
      (.join ⟨parked f fork,stack⟩ fork (.live ⟨Machine.frame lp (gather f.slots fork.left),[]⟩)
        (.live ⟨Machine.frame rp (gather f.slots fork.right),[]⟩),consume f x) :=
  extend (a := ⟨f,stack⟩) (x := x) (Serial.launch site yes left right)

theorem declined (no : accepts pol x f = false) :
    pulse (action p cfg pol) (current f stack x) (current {f with pc := fork.unstarted} stack (consume f x)) :=
  extend (a := ⟨f,stack⟩) (x := x) (Serial.deny site no)

variable (guard : Interleaving.serialGate f.proc.decl.body[f.pc]!.totalFork fork.leftPC fork.unstarted)
include guard

theorem dispatch : Transition p pol f ks x.1 x.2
    (.next {f with pc := if accepts pol x f then fork.leftPC else fork.unstarted} ks (consume f x).1)
    (consume f x).2 := by
  refine ⟨?_,rfl⟩
  rw [ParallelReturn.site_dispatch p _ _ site]
  cases yes : accepts pol x f
  · rw [(Bool.or_eq_false_iff.mp yes).1]
    rfl
  · rw [Interleaving.serial_start guard yes]
    rfl

end ViveProofs.Scheduling.Admission.Dynamic
