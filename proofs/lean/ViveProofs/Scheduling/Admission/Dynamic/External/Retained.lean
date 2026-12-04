-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Urgent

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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {trial : Poller τ} {real : Poller σ} {watch_ : Hosted.Driver τ}
  {project_ : τ → σ} {reason : τ → Option String}

def Store.project (view : τ → σ) (x : Store τ) : Store σ := (x.1,x.2.1,view x.2.2)

theorem split_path (cut : Script d p cfg policy t s b (xs ++ ys) u z r) :
    ∃ q w c, Script d p cfg policy t s b xs q w c ∧ Script d p cfg policy q w c ys u z r := by
  induction xs generalizing t s b with
  | nil => exact ⟨_,_,_,.nil,cut⟩
  | cons i xs ih =>
    cases cut with
    | cons go tail =>
      obtain ⟨_,_,_,pre,more⟩ := ih tail
      exact ⟨_,_,_,.cons go pre,more⟩

theorem Finished.same {e : Session σ} (one : Finished e b ts result_ x_) (two : Finished e b ts result' y_) :
    result_ = result' ∧ x_ = y_ := by
  obtain ⟨_,_,_,x,mem⟩ := one
  obtain ⟨_,_,_,y,m'⟩ := two
  obtain ⟨out,same_⟩ := Prod.mk.inj (x.unique y)
  obtain ⟨st,bits_⟩ := Prod.mk.inj same_
  obtain ⟨w,host⟩ := Prod.mk.inj st
  exact ⟨(Task.returned.inj out).1,Prod.ext (mem.symm.trans (w ▸ m')) (Prod.ext bits_ host)⟩

namespace Test
variable {e : Session τ} {z_ : Store τ} (law : Test e.graph e.driver d project_ reason) (time : Exact e b n out z_)
  (clear : reason z_.2.2 = none)
include law time clear

private theorem arrived (le : n ≤ ts.length) : Finished (actual e d project_) b ts out (Store.project project_ z_) := by
  obtain ⟨_,_,_,run,mem⟩ := time.ready le
  exact ⟨_,_,_,law.before run clear,mem⟩

private theorem bound (done : Finished (actual e d project_) b ts ans w_) : n ≤ ts.length := by
  obtain ⟨_,_,_,go,_⟩ := done
  obtain ⟨_,_,_,long,_⟩ := time.ready (ticks := ts ++ List.range n) (by simp)
  obtain ⟨task,w,r,pre,tail⟩ := split_path long
  have same := law.before pre (law.earlier tail clear)
  have eq := (Prod.mk.inj (go.unique same)).1
  subst task
  have stop_ : Finished e b ts ans (w.1.memory,r,w.2) := ⟨_,_,_,pre,rfl⟩
  exact ((time ts _ _).mp stop_).1

theorem retained : Exact (actual e d project_) b n out (Store.project project_ z_) := by
  intro ticks tag_ v
  constructor
  · intro done
    have le := law.bound time clear done
    exact ⟨le,done.same (law.arrived time clear le)⟩
  · rintro ⟨le,rfl,rfl⟩
    exact law.arrived time clear le

end Test

end ViveProofs.Scheduling.Admission.Dynamic.External
