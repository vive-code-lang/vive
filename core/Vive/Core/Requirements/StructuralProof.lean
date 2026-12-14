-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.EraseDups
import Vive.Analysis.Reachable.QueryProof
import Vive.Core.Requirements.Structural

namespace Vive.Core

open Analysis.Reachable

private theorem worklist (step : Ty → Option ParamStep) (t : Ty) :
    t.collectParams step = (collectFromRoots [t] step ParamStep.expand ParamStep.names).toOption.map List.eraseDups := by
  unfold Ty.collectParams collectFromRoots foldFromRoots
  rw [Fold.walk.eq_def]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  cases step t with
  | none => rfl
  | some row =>
    cases row <;> simp only [ParamStep.collect,ParamStep.expand,ParamStep.names,List.reverseAux,Except.toOption]
    case done | parameter => rw [Fold.walk.eq_def]; rfl
    case follow =>
      cases Fold.walk step ParamStep.expand _ _ _ _ with
      | none => rfl
      | some r => cases r <;> rfl

/-- Every successful query reports the distinct obligations in discovery order. -/
theorem ParamStep.collected (step : Ty → Option ParamStep) (t : Ty) :
    t.collectParams step =
      (reachableFromRoots [t] (children step)).toOption.map
        fun nodes => (nodes.flatMap (parameters step)).eraseDups := by
  rw [worklist, collectFromRoots_toOption, Option.map_map]
  rfl

theorem Ty.collectParams_iff {step : Ty → Option ParamStep} {t : Ty} :
    (t.collectParams step).isSome ↔ ∃ xs, reachableFromRoots [t] (ParamStep.children step) = .ok xs := by
  rw [ParamStep.collected]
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
  obtain ⟨nodes,ran⟩ := Ty.collectParams_iff.mp (Option.isSome_iff_exists.mpr ⟨_,admitted⟩)
  obtain ⟨_,reach,defined⟩ := reachableFromRoots_exact ran
  have present := (reach u).mpr path
  obtain ⟨_,good,_⟩ := defined u present
  refine ⟨?_,fun n hn => ?_⟩
  · cases h : step u <;> simp_all [ParamStep.children]
  rw [ParamStep.collected,ran] at admitted
  cases Option.some.inj admitted
  exact (mem_eraseDups ..).mpr (List.mem_flatMap.mpr ⟨_,present,hn⟩)

/-- Extending a permission rule without changing any successful step
    preserves the residual parameters throughout a reachable graph. -/
theorem Ty.collectParams_transport {before after : Ty → Option ParamStep} {t : Ty}
    (same : ∀ x v, before x = some v → after x = some v)
    (ran : t.collectParams before = some xs) : t.collectParams after = some xs := by
  obtain ⟨visited,old⟩ := Ty.collectParams_iff.mp (Option.isSome_iff_exists.mpr ⟨_,ran⟩)
  obtain ⟨_,_,closed⟩ := reachableFromRoots_exact old
  have eq (u : Ty) (hit : u ∈ visited) : after u = before u := by
    obtain ⟨_,step,_⟩ := closed u hit
    cases read_ : before u with
    | none => simp [ParamStep.children,read_] at step
    | some v => exact same _ _ read_
  have result := reachableFromRoots_transport (next := ParamStep.children after) old
    fun u h _ kids => by simpa only [ParamStep.children,eq u h] using kids
  have entries : visited.flatMap (ParamStep.parameters after) = visited.flatMap (ParamStep.parameters before) := by
    rw [List.flatMap,List.flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro u h
    simp only [ParamStep.parameters,eq u h]
  simpa only [ParamStep.collected,result,old,Except.toOption,Option.map,entries] using ran

end Vive.Core
