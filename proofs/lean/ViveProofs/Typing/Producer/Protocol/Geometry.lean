-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.CallArity
import ViveProofs.ControlFlow
import Vive.Core.Check.Capabilities.Projection
import Vive.Core.Check.Requirements
import Vive.Core.Reference.ParallelReturn

/-! The publication, resolution and parallel-safety passes jointly supply the control targets needed for an empty-grant assignment. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Capabilities

def Calls (p : Checked) (q : CheckedProc) :=
  ∀ {pc : Nat} {name ts args ws yes no}, q.code[pc]? = some (.step (.call name ts args ws) yes no) → (p.findProc? name).isSome

def Bounded (q : CheckedProc) :=
  ∀ {pc : Nat} {ins}, q.code[pc]? = some ins → ControlFlow.Within q.code.size ins

def Gates (q : CheckedProc) :=
  ∀ {pc : Nat} {left next_}, q.code[pc]? = some (.step .joinStart left next_) → ∃ site, Parallel.site q pc = .ok site

structure Valid (p : Checked) (q : CheckedProc) : Prop where
  calls : Calls p q
  bounded : Bounded q
  gates : Gates q

variable {o : Admission.Origin}

theorem produced_calls (ok : o.Produces source mode excluded p) (mem : q ∈ p.procs) : Calls p q := by
  intro pc name ts args ws yes no at_
  obtain ⟨f,hit,_⟩ := produced_arity ok mem at_
  rw [hit]; rfl

theorem produced_targets (ok : o.Produces source mode excluded p) (mem : q ∈ p.procs) : Bounded q := by
  obtain ⟨_,member,b,read_,view⟩ := ok.frame mem
  rcases ControlFlow.candidate ok member read_ with ⟨_,none_⟩ | form
  · have size := ControlFlow.same_count view
    rw [none_] at size
    intro pc ins read_
    have := (Array.getElem?_eq_some_iff.mp read_).1
    simp only [Array.size_empty] at size
    omega
  intro pc ins read_
  exact (ControlFlow.aligned_frame view form).edges _ (Array.mem_of_getElem? read_)

theorem Calls.workers (ok : Calls p q) (hit : Parallel.site q pc = .ok s) :
    (p.findProc? s.left.name).isSome ∧ (p.findProc? s.right.name).isSome := by
  obtain ⟨_,_,⟨_,left⟩,⟨_,right,_⟩⟩ := Reference.ParallelReturn.site_calls q pc s hit
  exact ⟨ok left,ok right⟩

theorem Calls.connected (ok : Calls p q) : Connected p q := by
  rintro ⟨ins,pc⟩ mem
  have fetch : q.code[pc]? = some ins := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
  change linked p q pc ins = true
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case call => exact ok fetch
  case joinStart =>
    unfold linked
    cases e : Parallel.site q pc
    · simp only [e]; rfl
    obtain ⟨a,b⟩ := ok.workers e
    simp only [e,Except.toOption,Option.all_some,a,b,Bool.true_and]

theorem fork (calls : Calls p q) (range_ : Bounded q) (hit : Parallel.site q pc = .ok s) : ForkTargets p q s := by
  obtain ⟨_,gate,_,⟨_,ry,rn⟩⟩ := Reference.ParallelReturn.site_calls _ _ _ hit
  obtain ⟨left,right⟩ := calls.workers hit
  obtain ⟨both,first⟩ := range_ ry
  obtain ⟨second,neither⟩ := range_ rn
  exact ⟨left,right,fun a b=>by cases a <;> cases b <;> assumption,(range_ gate).2⟩

theorem unscheduled (off : scheduled p = false) (mem : q ∈ p.procs) : q.decl.capabilities.used = false ∧
    ∀ {pc : Nat} {op yes no}, q.code[pc]? ≠ some (.step (.protocol op) yes no) := by
  have h := List.any_eq_false.mp off q mem
  simp only [usesSchedule,Bool.not_eq_true,Bool.or_eq_false_iff] at h
  refine ⟨h.1,fun {_} {_} {_} {_} hit=>?_⟩
  rw [←Array.any_toList,List.any_eq_false] at h
  exact h.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)) rfl

theorem Valid.targets (h : Valid p q) (off : scheduled p = false) (mem : q ∈ p.procs) :
    ∀ loc ∈ q.code.toList.zipIdx, Capabilities.targets p q loc.2 loc.1 := by
  obtain ⟨calls,range_,gates⟩ := h
  obtain ⟨_,absent⟩ := unscheduled off mem
  rintro ⟨ins,pc⟩ at_
  have hit : q.code[pc]? = some ins := by simpa using List.mem_zipIdx_iff_getElem?.mp at_
  have valid := range_ hit
  change Capabilities.targets p q pc ins
  cases ins with
  | ret _ | fault => exact True.intro
  | jump y => exact valid
  | step op y n =>
    cases op <;> try exact ⟨valid.1,fun _=>valid.2⟩
    case protocol => exact absent hit
    case call => exact ⟨calls hit,valid⟩
    case joinStart =>
      obtain ⟨site,found⟩ := gates hit
      exact ⟨site,by rw [found]; rfl,fork calls range_ found⟩


theorem neutral (structure_ : ∀ q ∈ p.procs, Valid p q) (off : scheduled p = false) : Neutral p :=
  fun q m=>⟨(unscheduled off m).1,(structure_ q m).targets off m⟩

theorem Valid.protocols (h : Valid p q) (off : scheduled p = false) (mem : q ∈ p.procs) :
    ∃ held, Vive.Core.Typing.Protocols p q held faults :=
  Blank.protocols (fun _ k=>(unscheduled off k).1) mem (h.targets off mem)

theorem enabled (mem : q ∈ p.procs) {pc : Nat} (hit : q.code[pc]? = some (.step .joinStart y n)) :
    Requirements.needsInference p := by
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have local_ : Parallel.hasGate q := Array.any_eq_true.mpr ⟨pc,hi,by simp only [eq]⟩
  have workers : Requirements.hasWorkers p := List.any_eq_true.mpr ⟨q,mem,by simp [local_]⟩
  simp [Requirements.needsInference,workers]

def SafetyChecked (p : Checked) :=
  Requirements.needsInference p → ∃ table, Nonempty (Requirements.Inference p [] [] table)

theorem SafetyChecked.gates (h : SafetyChecked p) (mem : q ∈ p.procs) : Gates q := by
  intro pc a b at_
  obtain ⟨_,⟨inferred⟩⟩ := h (enabled mem at_)
  exact inferred.gate_site mem at_

theorem validates (ok : o.Produces source mode excluded p) (safe : SafetyChecked p) (mem : q ∈ p.procs) : Valid p q :=
  ⟨produced_calls ok mem,produced_targets ok mem,safe.gates mem⟩

theorem checked_geometry (ok : Vive.Core.check source = .ok p) (ordinary : Admission.Ordinary p) : ∀ q ∈ p.procs, Valid p q := by
  obtain ⟨_,origin⟩ := check_bodies ok
  exact fun _ mem=>validates origin (check_inference ok ordinary) mem

theorem rechecked_geometry {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) (ordinary : Admission.Ordinary p) :
    ∀ q ∈ p.procs, Valid p q := by
  obtain ⟨_,origin⟩ := img.recheck_bodies ok
  exact fun _ mem=>validates origin (img.recheck_inference ok ordinary) mem

end ViveProofs.Typing.Producer.Protocol
