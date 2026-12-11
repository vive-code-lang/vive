-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Reflection
import ViveProofs.Divergence.Serial
import Vive.Core.Reference.Provider.Prefix

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open ViveProofs.Divergence (Configuration Continues)
open ViveProofs.Concurrency.Serial (Known)

namespace Physical
abbrev Point (σ : Type) := Configuration (Cursor σ)

def launch (q : CheckedProc) (args : Slots) (m : Memory) (s : Cursor σ) : Point σ :=
  ⟨Machine.frame q args,[],m,s⟩

def lift (p : Checked) (x : Point σ) : Point σ :=
  ⟨(Virtual.map p).frame x.frame,(Virtual.map p).stack x.stack,x.memory,x.host⟩

def edge (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (x y : Point σ) :=
  Step p pol driver x.frame x.stack x.memory x.host (.next y.frame y.stack y.memory) y.host

def Kept (p : Checked) (x : Point σ) := Known p x.frame x.stack

variable {q : CheckedProc} {p : Checked} {driver : Provider.Oracle σ} {pol : RunPolicy} {x y : Point σ}

theorem edge.kept (step : edge p pol driver x y) (ok : Kept p x) : Kept p y := Step.known step ok

theorem edge.lifts (step : edge p pol driver x y) (ok : Kept p x) :
    Continues (Virtual.graph p) pol (supply p pol driver) (lift p x) (lift p y) :=
  Step.offered step ok.1

theorem retreat (ok : Kept p x)
    (step : Continues (Virtual.graph p) pol (supply p pol driver) (lift p x) y) :
    ∃ z, edge p pol driver x z ∧ lift p z = y := by
  obtain ⟨f,ks,m,h⟩ := y
  obtain ⟨out,actual,eq⟩ := reflected ok.1 step
  cases out with
  | stop => cases eq
  | next g stack mem => cases eq; exact ⟨⟨g,stack,m,h⟩,actual,rfl⟩

/-- A finite prefix of active instructions before an outcome,
    including the instant at which a provider may block. -/
inductive Track (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (initial : Point σ) : Point σ → Prop where
  | root : Track p pol driver initial initial
  | next {x y : Point σ} (path : Track p pol driver initial x) (step : edge p pol driver x y) : Track p pol driver initial y

theorem Track.kept (path : Track p pol driver x y) (valid : Kept p x) : Kept p y := by
  induction path with
  | root => exact valid
  | next _ step ih => exact step.kept ih

abbrev Prefix (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (q : CheckedProc) (args : Slots) (m : Memory) (s : Cursor σ) :=
  Track p pol driver (launch q args m s)

abbrev Past (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (q : CheckedProc) (args : Slots)
    (m : Memory) (s : Cursor σ) (x : Point σ) :=
  Provider.Prefix (Virtual.graph p) pol (supply p pol driver) (Virtual.worker p q) args m s x.frame x.stack x.memory x.host

variable (found : Machine.findProc p key = .ok q)
include found

theorem Prefix.known (path : Prefix p pol driver q args m s x) : Kept p x := path.kept (Known.entry found)

theorem Prefix.past (path : Prefix p pol driver q args m s x) : Past p pol driver q args m s (lift p x) := by
  induction path with
  | root => exact .begin
  | next prefix_ step ih => exact .next ih (step.lifts (Prefix.known found prefix_))

theorem past_iff : Past p pol driver q args m s y ↔ ∃ x, Prefix p pol driver q args m s x ∧ lift p x = y := by
  constructor
  · obtain ⟨f,ks,n,k⟩ := y
    intro path
    change Provider.Prefix (Virtual.graph p) pol (supply p pol driver) (Virtual.worker p q) args m s f ks n k at path
    induction path with
    | begin => exact ⟨_,.root,rfl⟩
    | @next _ _ _ _ g stack n k prev step ih =>
      obtain ⟨x,before,same⟩ := ih
      have edge_ : Continues (Virtual.graph p) pol (supply p pol driver) (lift p x) ⟨g,stack,n,k⟩ := by rw [same]; exact step
      obtain ⟨u,go,eq⟩ := retreat (Prefix.known found before) edge_
      exact ⟨u,.next before go,eq⟩
  · rintro ⟨x,path,rfl⟩
    exact Prefix.past found path

end Physical

end ViveProofs.Scheduling.Admission.Dynamic.External
