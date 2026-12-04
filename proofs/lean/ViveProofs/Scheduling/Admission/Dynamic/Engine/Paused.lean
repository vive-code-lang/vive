-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Outside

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
open ParallelReturn (resumeCaller)
open Provider (save)

open Machine (frame findProc)
open Serial (restored)
variable {arm : Parallel.Arm} (line : f.proc.code[f.pc]? = some (.step (.call arm.name ts arm.slots []) y n))
  (found : findProc p arm.name = .ok q) (local_ : q.decl.nativeLeaf.isNone)
include line found local_

theorem enter_reaches (h : e.Reaches p pol (frame q (gather f.slots arm)) [] x i target z) :
    e.Reaches p pol f stack x (i+1) target z := by
  obtain ⟨_,path⟩ := h
  exact ⟨_,.next (enter line found local_) path.inside⟩

theorem pending_call (watch : target ≠ f) (h : e.Path p pol f stack x count target tail z) :
    (∃ i, i+1=count ∧ e.Reaches p pol (frame q (gather f.slots arm)) [] x i target z) ∨
      ∃ i j tag slots v, i+j+1=count ∧ e.Passage p pol (frame q (gather f.slots arm)) [] x i (.returned tag slots) v ∧
        e.Path p pol (restored f arm (if tag then y else n) slots) stack v j target tail z := by
  cases count with
  | zero => cases h; exact (watch rfl).elim
  | succ count =>
    have entered := h.continued (y := x) (enter line found local_)
    rcases divided_call (ks := []) entered rfl with inside | ⟨i,j,tag,slots,v,rfl,done,go⟩
    · exact .inl ⟨_,rfl,inside⟩
    · exact .inr ⟨_,_,_,_,_,rfl,done,go⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
