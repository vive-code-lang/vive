-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Rigid.Finish
import ViveProofs.Inference.Bodies.Conversions.Close

/-! The interval criterion for a generated numeric row
    quantifies over all type assignments that satisfy
    the equations and the selected conversion hints. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open NumericRequirements (Legal normalized_empty empty_accepts)
open Occurrences.Rows (Report emitted emitted_eq)
open Conversions (models representation)
open ViveProofs.Parser (reads_bind)

def Permits (env : TypeEnv) (a : Ty) (d : NumericDomain) (ds : List Demand) :=
  ∀ use ∈ ds, use.permits env (some a) d

structure Ready (q : Problem) (a : Ty) : Prop where
  valid : Valid q.store
  hints : HintsAllocated q
  rigid : q.binder? = some a
  unused : q.needs = {}

theorem Ready.operations (start : Ready q a) (legal : Legal d) :
    (∃ z, Parser.Reads solveConstraints q () z ∧ z.needs.accepts d) ↔
      (∃ σ, models q σ) ∧ ∃ ds, Permits q.env a d ds ∧ ∀ σ, models q σ → demands σ q.constraints.toList = ds := by
  have result := solveConstraints_iff q (represents_model start.valid) start.hints
    (start.unused.symm ▸ normalized_empty) legal
  simp only [Parser.Reads]
  rw [result,Satisfies]
  refine and_congr_right fun sat => ?_
  rw [uses_iff sat]
  simp only [Inference.Permitted,Permits,models,start.rigid,start.unused,empty_accepts legal,true_and]

theorem Ready.same (start : Ready q a) (hit : Parser.Reads solveConstraints q () z) :
    Common z row r ↔ ∀ σ, models q σ → emitted q row σ = r := by
  have rep := representation start.valid start.unused start.hints hit
  have fields := Persistence.solve_keeps.success hit
  simp only [Common,rep.models,emitted_eq fields.signatures]

abbrev Choices := List Demand → Report → Prop

def Individual (ps : Choices) (ds : List Demand) (r : Report) :=
  ∀ us c, ps us c ↔ us = ds ∧ c = r

def Accepted (ps : Choices) (env : TypeEnv) (a : Ty) (w : Work) (r : Report) (d : NumericDomain) :=
  ∃ ds, Individual ps ds r ∧ Permits env a d ds ∧ Fits env a w r d

def Generated (q : Problem) (row : Inferred) : Choices :=
  fun us r => ∃ σ, models q σ ∧ demands σ q.constraints.toList = us ∧ emitted q row σ = r

def fixed (q : Problem) (row : Inferred) (r : Report) (d : NumericDomain) :=
  ∃ f z, Parser.Reads (solveConstraints >>= fun _ => Elaboration.finish row) q f z ∧
    r = ⟨Finalization.visible f,row.stored⟩ ∧ z.needs.accepts d

theorem Ready.criterion (start : Ready q a) (legal : Legal d) (row : Inferred) (r : Report) :
    fixed q row r d ↔ Accepted (Generated q row) q.env a row.work r d := by
  have pass (z) (check : Parser.Reads solveConstraints q () z) := Persistence.solve_keeps.success check
  have done_ (z) (check : Parser.Reads solveConstraints q () z) :=
    finalize ((pass z check).carries.binder.trans start.rigid) legal row r
  constructor
  · rintro ⟨f,out,both,eq,fit⟩
    obtain ⟨⟨⟩,z,solve,finish_⟩ := (reads_bind ..).mp both
    obtain ⟨all,prior,vals⟩ := (done_ z solve).mp ⟨_,_,finish_,eq,fit⟩
    obtain ⟨⟨σ,m⟩,ds,perm,dem⟩ := (start.operations legal).mp ⟨_,solve,prior⟩
    have sites := (start.same solve).mp all
    refine ⟨ds,?_,perm,(pass z solve).env ▸ vals⟩
    intro us c
    constructor
    · rintro ⟨τ,h,rfl,rfl⟩
      exact ⟨dem τ h,sites τ h⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨σ,m,dem σ m,sites σ m⟩
  · rintro ⟨ds,exact_,perm,vals⟩
    obtain ⟨σ,m,_⟩ := (exact_ ds r).mpr ⟨rfl,rfl⟩
    have chosen τ (h : models q τ) := (exact_ _ _).mp ⟨τ,h,rfl,rfl⟩
    obtain ⟨z,solve,prior⟩ := (start.operations legal).mpr ⟨⟨σ,m⟩,ds,perm,fun τ h => (chosen τ h).1⟩
    have all := (start.same solve).mpr fun τ h => (chosen τ h).2
    obtain ⟨f,out,read,eq,fit⟩ := (done_ z solve).mpr ⟨all,prior,(pass z solve).env.symm ▸ vals⟩
    exact ⟨f,out,(reads_bind ..).mpr ⟨_,_,solve,read⟩,eq,fit⟩

end ViveProofs.Inference.Bodies.Rigid
