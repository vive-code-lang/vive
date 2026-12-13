-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.EraseDups
import Vive.Analysis.Reachable.QueryProof
import Vive.Core.Requirements.Structural

namespace Vive.Core

open Analysis.Reachable
theorem ParamStep.collected (step : Ty → Option ParamStep) (t : Ty) :
    collect step t =
      (reachableFromRoots [t] (children step)).toOption.map
        fun nodes => (nodes.flatMap (parameters step)).eraseDups := by
  rw [collect,collectFromRoots_toOption,Option.map_map]
  rfl

theorem Ty.collectParams_iff {step : Ty → Option ParamStep} {t : Ty} :
    (t.collectParams step).isSome ↔ ∃ xs, reachableFromRoots [t] (ParamStep.children step) = .ok xs := by
  unfold Ty.collectParams
  rw [ParamStep.collected]
  cases h : step t with
  | none =>
    constructor
    · intro no; contradiction
    rintro ⟨xs,got⟩
    obtain ⟨_,bound,closed⟩ := reachableFromRoots_exact got
    obtain ⟨_,allowed,_⟩ := closed _ ((bound _).mpr (.root List.mem_cons_self))
    simp [ParamStep.children,h] at allowed
  | some move =>
    cases move with
    | done =>
      constructor
      · intro _
        apply admits_iff_finite_solution.mpr
        refine ⟨[t],fun _ h => h,?_⟩
        intro x mem
        cases List.mem_singleton.mp mem
        exact ⟨[],by simp [ParamStep.children,h],by simp⟩
      · intro _; rfl
    | fields _ | element _ =>
      cases reachableFromRoots [t] (ParamStep.children step) <;> simp [Except.toOption]

theorem Ty.collectParams_step {step : Ty → Option ParamStep} {t : Ty} (ok : (t.collectParams step).isSome) :
    ∃ cs, ParamStep.children step t = .ok cs ∧ ∀ u ∈ cs, (u.collectParams step).isSome := by
  obtain ⟨xs,got⟩ := Ty.collectParams_iff.mp ok
  obtain ⟨_,covered,closed⟩ := reachableFromRoots_exact got
  obtain ⟨cs,defined,all⟩ := closed _ ((covered _).mpr (.root List.mem_cons_self))
  refine ⟨cs,defined,fun u h => Ty.collectParams_iff.mpr ?_⟩
  exact admits_iff_finite_solution.mpr ⟨xs,by simp [all u h],closed⟩

/-- Every represented node permits the operation. Any residual requirements
    of that node occur in the root's summary, including along recursive paths. -/
theorem Ty.collectParams_covers {step : Ty → Option ParamStep} {t u : Ty}
    (admitted : t.collectParams step = some deps)
    (path : Analysis.Reachable.Reach [t] (ParamStep.children step) u) :
    (step u).isSome ∧ ∀ n ∈ ParamStep.parameters step u, n ∈ deps := by
  unfold Ty.collectParams at admitted
  rw [ParamStep.collected] at admitted
  cases root : step t with
  | none => simp [root] at admitted
  | some x =>
    cases x
    case done ns =>
      have same : u = t := by
        induction path with
        | root member => simpa using member
        | step _ called member ih =>
          rw [ih] at called
          simp [ParamStep.children,root] at called
          subst_vars
          contradiction
      subst u
      simp [root] at admitted
      simp [ParamStep.parameters,root,admitted]
    all_goals
      cases ran : Analysis.Reachable.reachableFromRoots [t] (ParamStep.children step) with
      | error => simp [root,ran,Except.toOption] at admitted
      | ok found =>
        obtain ⟨_, reach, defined⟩ := Analysis.Reachable.reachableFromRoots_exact ran
        have present := (reach u).2 path
        obtain ⟨_,good,_⟩ := defined u present
        refine ⟨?_, ?_⟩
        · cases h : step u <;> simp_all [ParamStep.children]
        · intro n hn
          simp [root,ran,Except.toOption] at admitted
          subst deps
          exact (mem_eraseDups ..).mpr (List.mem_flatMap.mpr ⟨_,present,hn⟩)

/-- Extending a permission rule without changing any successful step
    preserves the residual parameters throughout a reachable graph. -/
theorem Ty.collectParams_transport {before after : Ty → Option ParamStep} {t : Ty}
    (same : ∀ x v, before x = some v → after x = some v)
    (ran : t.collectParams before = some xs) : t.collectParams after = some xs := by
  obtain ⟨visited,old⟩ := Ty.collectParams_iff.mp (show (t.collectParams before).isSome by simp [ran])
  obtain ⟨_,reached,closed⟩ := reachableFromRoots_exact old
  have eq (u : Ty) (hit : u ∈ visited) : after u = before u := by
    obtain ⟨_,step,_⟩ := closed u hit
    cases read_ : before u with
    | none => simp [ParamStep.children,read_] at step
    | some v => exact same _ _ read_
  have result := reachableFromRoots_transport (next := ParamStep.children after) old
    fun u h _ kids => by simpa only [ParamStep.children,eq u h] using kids
  have summary : ParamStep.collect after t = ParamStep.collect before t := by
    rw [ParamStep.collected,ParamStep.collected,result,old]
    have entries : visited.flatMap (ParamStep.parameters after) = visited.flatMap (ParamStep.parameters before) := by
      rw [List.flatMap,List.flatMap]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro u h
      simp only [ParamStep.parameters,eq u h]
    exact congrArg (fun ns : List String => some ns.eraseDups) entries
  have initial := eq t ((reached t).mpr (.root List.mem_cons_self))
  simpa only [Ty.collectParams,initial,summary] using ran

end Vive.Core
